import Order67ThirteenHighTwelveLocalEndpoint
import Order67ThirteenHighTwelveLocalEndpointBudget
import Order67ThirteenHighTwelveAfterIsolation
import Order67ThirteenHighTwelveAfterIsolationGradeSums
import Order67ThirteenHighTwelveFourMarkHighTen
import Order67ThirteenHighTwelveFourMarkTightContacts

/-! A (10,5) row with old high grades at most nine must enlarge. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint exists_endpoint)
open TwelveHighUpper (bare_row_card bare_row_independent omitted_of_positive_low_contacts)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}

theorem grade_ten_five_row_must_enlarge
    (ctx : ManyHigh.Context G H) (hAlpha : G.indepNum = 12)
    (hxH : x ∈ H) (hx10 : bareDegree G x = 10) (hx5 : spokes G H x = 5)
    (hOld : ∀ y ∈ H, Bare G x y → bareDegree G y ≤ 9) :
    ∃ e : Endpoint G H (bareRow G x), 11 ≤ e.J.card := by
  obtain ⟨e⟩ := exists_endpoint (G := G) (H := H) (bare_row_independent x)
  obtain ⟨hSize,hWidth,hRet,hContact⟩ := e.bare_row_bounds
  have hMax := e.independent.card_le_indepNum.trans_eq hAlpha
  by_cases hBig : 11 ≤ e.J.card
  · exact ⟨e,hBig⟩
  · have hStep : e.steps = 0 := by omega
    have hJ : e.J.card = 10 := by omega
    let A := bareRow G x
    have hAcard : A.card = 10 := by change (bareRow G x).card = 10; rw [bare_row_card,hx10]
    have hKeep : A ⊆ e.J := by
      have hh := (enlargement_chain_bounds e.chain.toEnlargementChain).2.1
      change (A \ e.J).card ≤ e.steps at hh
      have hz : (A \ e.J).card = 0 := by omega
      exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hz)
    have hAJ : A = e.J := eq_of_subset_of_card_le hKeep (by omega)
    have hCut := (ManyHigh.bare_row_cut (G := G) (H := H) x).1
    change (A ∩ H).card + spokes G H x = bareDegree G x at hCut
    have hAH : (A ∩ H).card = 5 := by omega
    have hPart := card_sdiff_add_card_inter A H
    have hLow : (A \ H).card = 5 := by omega
    have hRootO : x ∉ e.J := omitted_of_positive_low_contacts e.independent (by
      change 0 < e.retainedLow x
      omega)
    have hRoot := e.raw_root_floor ctx hxH hRootO
    have hFloor : e.floor = 63 := by simp [Endpoint.floor,hJ]
    rw [hFloor] at hRoot
    have hRaw := ctx.raw_partition_bound e.J
    change e.raw ≤ 5 * (e.J \ H).card + ∑ y ∈ e.J ∩ H, bareDegree G y at hRaw
    rw [← hAJ] at hRaw
    have hEach (y : Fin 67) (hy : y ∈ A ∩ H) : bareDegree G y ≤ 9 := by
      have hyA := (mem_inter.mp hy).1
      exact hOld y (mem_inter.mp hy).2 (mem_filter.mp hyA).2
    have hSum := sum_le_sum hEach
    have hNine : (∑ _y ∈ A ∩ H, (9 : ℕ)) = 45 := by simp [hAH]
    rw [hNine] at hSum
    change e.raw ≤ 5 * (A \ H).card + ∑ y ∈ A ∩ H, bareDegree G y at hRaw
    omega

#print axioms grade_ten_five_row_must_enlarge
end Erdos151.Order67.AfterIsolation

/-! Four isolated marks force the successor to select most of the marks. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint)
open TwelveHighUpper (omitted_of_positive_low_contacts)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}

theorem four_marks_grade_ten_row_successor_profile
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h : Conclusion G H) (hm : (H.filter fun y => spokes G H y = 8).card = 4)
    (hxH : x ∈ H) (hx10 : bareDegree G x = 10) (hx5 : spokes G H x = 5)
    (hOld : ∀ y ∈ H, Bare G x y → bareDegree G y ≤ 9) :
    ∃ e : Endpoint G H (bareRow G x), e.marks.card = 4 ∧
      ((e.J.card = 11 ∧ e.markCount = 2 ∧ 4 ≤ e.retainedLow x ∧
          e.retainedLow x + e.deficit + e.lowExcess ≤ 5) ∨
       (e.J.card = 12 ∧ 3 ≤ e.markCount ∧ e.markCount ≤ 4 ∧ 3 ≤ e.retainedLow x ∧
          e.retainedLow x + e.deficit + e.lowExcess ≤ 3 * e.markCount - 6)) := by
  obtain ⟨e,hn⟩ := grade_ten_five_row_must_enlarge ctx hAlpha hxH hx10 hx5 hOld
  obtain ⟨hSize,_,hRet,_⟩ := e.bare_row_bounds
  have hMax := e.independent.card_le_indepNum.trans_eq hAlpha
  have hMarks0 : (bareRow G x ∩ e.marks).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    have hyRow := (mem_inter.mp hy).1
    have hyM := (mem_inter.mp hy).2
    have hyH := (mem_filter.mp hyM).1
    have hy8 := (mem_filter.mp hyM).2
    have hxy := (mem_filter.mp hyRow).2
    exact (h.1 y hyH hy8).1 x hxH hxy.1.symm
  have hMarkGrowth := enlargement_chain_high_count (H := e.marks) e.chain.toEnlargementChain
  change e.markCount + ((bareRow G x ∩ e.marks) \ e.J).card ≤
    (bareRow G x ∩ e.marks).card + 2 * e.steps at hMarkGrowth
  have hxO : x ∉ e.J := omitted_of_positive_low_contacts e.independent (by
    change 0 < e.retainedLow x
    omega)
  have hIso (y : Fin 67) (hyH : y ∈ H) (hy8 : spokes G H y = 8) : bareContacts G H y = 0 := by
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr (fun z hz =>
      (h.1 y hyH hy8).1 z (mem_filter.mp hz).1 (mem_filter.mp hz).2.1)
  have hBudget := e.isolated_budget ctx hH hIso hxH hxO
  have hx8 : spokes G H x ≠ 8 := by omega
  rw [if_neg hx8] at hBudget
  have hMarks : e.marks.card = 4 := hm
  have hFloor := e.floor_cases (by omega) hAlpha
  refine ⟨e,hMarks,?_⟩
  rcases hFloor with ⟨hn,hf⟩ | ⟨hn,hf⟩ | ⟨hn,hf⟩ | ⟨hn,hf⟩ <;> omega

#print axioms four_marks_grade_ten_row_successor_profile
end Erdos151.Order67.AfterIsolation

/-! The order-eleven successor is an exact two-mark full-high-gain row. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint)
open TwelveHighUpper (omitted_of_positive_low_contacts)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}

theorem four_marks_grade_ten_eleven_saturation
    (ctx : ManyHigh.Context G H) (h : Conclusion G H)
    (hxH : x ∈ H) (hx10 : bareDegree G x = 10) (hx5 : spokes G H x = 5)
    (hOld : ∀ y ∈ H, Bare G x y → bareDegree G y ≤ 9)
    (e : Endpoint G H (bareRow G x)) (hn : e.J.card = 11) (hk : e.markCount = 2) :
    e.steps = 1 ∧ e.width = 7 ∧ e.retainedLow x = 4 ∧ e.totalContacts x = 9 ∧
      e.raw = 81 ∧ e.lowExcess = 0 ∧
      ((bareRow G x ∩ H) \ e.J).card = 0 := by
  obtain ⟨hSize,hWidth,hRet,hContact⟩ := e.bare_row_bounds
  have hStep : e.steps = 1 := by omega
  have hxO : x ∉ e.J := omitted_of_positive_low_contacts e.independent (by
    change 0 < e.retainedLow x
    omega)
  let A := bareRow G x
  let M := e.J ∩ e.marks
  let N := e.J \ A
  have hSub : M ⊆ N := by
    intro y hy
    have hyJ := (mem_inter.mp hy).1
    have hyM := (mem_inter.mp hy).2
    have hyH := (mem_filter.mp hyM).1
    have hy8 := (mem_filter.mp hyM).2
    have hyA : y ∉ A := by
      intro hyA
      have hxy := (mem_filter.mp hyA).2
      exact (h.1 y hyH hy8).1 x hxH hxy.1.symm
    exact mem_sdiff.mpr ⟨hyJ,hyA⟩
  have hNew := (enlargement_chain_bounds e.chain.toEnlargementChain).2.2
  change N.card ≤ 2 * e.steps at hNew
  have hMcard : M.card = 2 := hk
  have hEq : M = N := eq_of_subset_of_card_le hSub (by omega)
  let S := e.J ∩ H
  let w (y : Fin 67) := if spokes G H y = 8 then 1 else 0
  have hEach (y : Fin 67) (hy : y ∈ S) : bareDegree G y + w y ≤ 9 := by
    have hyJ := (mem_inter.mp hy).1
    have hyH := (mem_inter.mp hy).2
    by_cases hy8 : spokes G H y = 8
    · simp [w,hy8,marked_grade h y hyH hy8]
    · have hyA : y ∈ A := by
        by_contra hyA
        have hyN : y ∈ N := mem_sdiff.mpr ⟨hyJ,hyA⟩
        have hyM : y ∈ M := hEq.symm ▸ hyN
        exact hy8 (mem_filter.mp (mem_inter.mp hyM).2).2
      have hy9 := hOld y hyH (mem_filter.mp hyA).2
      simpa [w,hy8] using hy9
  have hSum := sum_le_sum hEach
  have hFilter : S.filter (fun y => spokes G H y = 8) = e.J ∩ e.marks := by
    ext y
    simp [S,Endpoint.marks,and_assoc]
  have hwSum : (∑ y ∈ S, w y) = e.markCount := by
    dsimp [w]
    rw [← sum_filter,hFilter,sum_const,smul_eq_mul,mul_one]
    rfl
  rw [sum_add_distrib,hwSum,sum_const,smul_eq_mul] at hSum
  have hRaw := ctx.raw_partition_bound e.J
  change e.raw ≤ 5 * (e.J \ H).card + ∑ y ∈ S, bareDegree G y at hRaw
  have hPart := card_sdiff_add_card_inter e.J H
  change (e.J \ H).card + e.width = e.J.card at hPart
  change (∑ y ∈ S, bareDegree G y) + e.markCount ≤ S.card * 9 at hSum
  have hScard : S.card = e.width := rfl
  have hBound : e.raw + e.markCount ≤ 5 * e.J.card + 4 * e.width := by omega
  have hRetCap : e.retainedLow x ≤ (e.J \ H).card := card_filter_le _ _
  have hRoot := e.raw_root_floor ctx hxH hxO
  have hFloor : e.floor = 74 := by simp [Endpoint.floor,hn]
  rw [hFloor] at hRoot
  omega

#print axioms four_marks_grade_ten_eleven_saturation
end Erdos151.Order67.AfterIsolation

/-! The order-twelve, three-mark successor is a full-high-gain terminal. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint)
open TwelveHighUpper (omitted_of_positive_low_contacts)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}

theorem four_marks_grade_ten_twelve_three_marks_saturation
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (h : Conclusion G H)
    (hGrade : ∀ y ∈ H, bareDegree G y ≤ 9 + (7 - spokes G H y))
    (hxH : x ∈ H) (hx10 : bareDegree G x = 10) (hx5 : spokes G H x = 5)
    (e : Endpoint G H (bareRow G x)) (hm : e.marks.card = 4)
    (hn : e.J.card = 12) (hk : e.markCount = 3) :
    e.steps = 2 ∧ e.width = 9 ∧ e.retainedLow x = 3 ∧ e.totalContacts x = 8 ∧
      e.deficit = 0 ∧ e.lowExcess = 0 ∧ 90 ≤ e.raw ∧ e.raw ≤ 93 ∧
      ((bareRow G x ∩ H) \ e.J).card = 0 := by
  obtain ⟨hSize,hWidth,hRet,hContact⟩ := e.bare_row_bounds
  have hStep : e.steps = 2 := by omega
  have hxO : x ∉ e.J := omitted_of_positive_low_contacts e.independent (by
    change 0 < e.retainedLow x
    omega)
  have hIso (y : Fin 67) (hyH : y ∈ H) (hy8 : spokes G H y = 8) : bareContacts G H y = 0 := by
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr (fun z hz =>
      (h.1 y hyH hy8).1 z (mem_filter.mp hz).1 (mem_filter.mp hz).2.1)
  have hBudget := e.isolated_budget ctx hH hIso hxH hxO
  have hx8 : spokes G H x ≠ 8 := by omega
  rw [if_neg hx8] at hBudget
  have hFloor : e.floor = 84 := by simp [Endpoint.floor,hn]
  rw [hFloor] at hBudget
  have hZero : e.retainedLow x = 3 ∧ e.deficit = 0 ∧ e.lowExcess = 0 := by omega
  have hGradeDisc (y : Fin 67) (hy : y ∈ H) :
      bareDegree G y + (if spokes G H y = 8 then 1 else 0) ≤
        9 + (7 - spokes G H y) := by
    by_cases hy8 : spokes G H y = 8
    · simp [hy8,marked_grade h y hy hy8]
    · simpa [hy8] using hGrade y hy
  have hRaw := (e.discounted_raw ctx hGradeDisc).1
  have hRoot := e.raw_root_floor ctx hxH hxO
  rw [hFloor] at hRoot
  have hWidth9 : e.width = 9 := by omega
  have hHi : bareContacts G H x = 5 := by
    have hSplit : bareDegree G x = spokes G H x + bareContacts G H x := by
      simpa [spokes,ElevenHighThirteen.lows,bareDegree,bareContacts] using
        (bareContacts_partition (I := univ) (H := H) (G := G) x).symm
    omega
  have hHiCap : bareContacts G (e.J ∩ H) x ≤ 5 := by
    have hh : bareContacts G (e.J ∩ H) x ≤ bareContacts G H x :=
      card_le_card (filter_subset_filter _ inter_subset_right)
    omega
  have hPart := bareContacts_partition (G := G) (I := e.J) (H := H) x
  change e.retainedLow x + bareContacts G (e.J ∩ H) x = e.totalContacts x at hPart
  omega

#print axioms four_marks_grade_ten_twelve_three_marks_saturation
end Erdos151.Order67.AfterIsolation

/-! Every grade-ten root in the four-mark terminal has a genuine successor. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}

theorem four_marks_ten_grade_ten_root_must_enlarge
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12) (h : Conclusion G H)
    (hGrade : ∀ z ∈ H, bareDegree G z ≤ 9 + (7 - spokes G H z))
    (hTop : ∀ z ∈ H, bareDegree G z ≤ 10)
    (hNoTenSix : ∀ z ∈ H, bareDegree G z = 10 → spokes G H z ≠ 6)
    (e : LocalEndpoint.Endpoint G H I) (huH : u ∈ H) (hu8 : spokes G H u = 8)
    (huJ : u ∉ e.J) (hm : e.marks.card = 4) (hn : e.J.card = 10)
    (hw : e.width = 4) (hk : e.markCount = 1) (hr : e.retainedLow u = 6)
    (hd : e.deficit = 4) (hRaw : e.raw = 67)
    (x : Fin 67) (hxH : x ∈ H) (hx10 : bareDegree G x = 10) :
    x ∈ e.J ∧ spokes G H x = 5 ∧
      ∃ f : LocalEndpoint.Endpoint G H (bareRow G x), 11 ≤ f.J.card := by
  have hxJ : x ∈ e.J := by
    by_contra hxJ
    have hh := four_marks_ten_omitted_high_grade_at_most_nine ctx hH h e huH hu8 huJ hm hn hw hk hr hd hRaw x hxH hxJ
    omega
  have hTen := four_marks_ten_profile_two_grade_tens ctx h hGrade hTop hNoTenSix e hn hw hk hRaw (by omega)
  have hx5 := hTen.2.2 x (mem_filter.mpr ⟨mem_inter.mpr ⟨hxJ,hxH⟩,hx10⟩)
  have hOld (y : Fin 67) (hyH : y ∈ H) (hxy : Bare G x y) : bareDegree G y ≤ 9 := by
    have hyJ : y ∉ e.J := fun hyJ => e.independent hxJ hyJ hxy.1.ne hxy.1
    exact four_marks_ten_omitted_high_grade_at_most_nine ctx hH h e huH hu8 huJ hm hn hw hk hr hd hRaw y hyH hyJ
  exact ⟨hxJ,hx5,grade_ten_five_row_must_enlarge ctx hAlpha hxH hx10 hx5 hOld⟩

#print axioms four_marks_ten_grade_ten_root_must_enlarge
end Erdos151.Order67.AfterIsolation
