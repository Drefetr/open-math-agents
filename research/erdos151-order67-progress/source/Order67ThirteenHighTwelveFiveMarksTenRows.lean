import Order67ThirteenHighTwelveAfterIsolation
import Order67ThirteenHighTwelveAfterIsolationGradeSums
import Order67ThirteenHighTwelveLocalEndpointBudget

/-! Four isolated marks force all grade-ten highs to be mutually nonadjacent. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem four_marks_grade_ten_highs_independent
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (h : Conclusion G H)
    (hm : 4 ≤ (H.filter fun z => spokes G H z = 8).card) :
    G.IsIndepSet ((H.filter fun z => bareDegree G z = 10) : Finset (Fin 67)) := by
  intro x hx y hy hxy hAdj
  have hxH := (mem_filter.mp hx).1
  have hyH := (mem_filter.mp hy).1
  have hx10 := (mem_filter.mp hx).2
  have hy10 := (mem_filter.mp hy).2
  let M := H.filter fun z => spokes G H z = 8
  have hxM : x ∉ M := by
    intro hxM
    have hh := marked_grade h x hxH (mem_filter.mp hxM).2
    omega
  have hyM : y ∉ M := by
    intro hyM
    have hh := marked_grade h y hyH (mem_filter.mp hyM).2
    omega
  have hCutX := (h.2 x hxH).2 (by omega)
  have hCutY := (h.2 y hyH).2 (by omega)
  have hHi (v : Fin 67) : bareDegree G v = spokes G H v + bareContacts G H v := by
    simpa [spokes,ElevenHighThirteen.lows,bareDegree,bareContacts] using
      (bareContacts_partition (I := univ) (H := H) (G := G) v).symm
  have hxHi : 5 ≤ bareContacts G H x := by have hh := hHi x; omega
  have hyHi : 5 ≤ bareContacts G H y := by have hh := hHi y; omega
  let A := (H.filter (Bare G x)).erase y
  let B := (H.filter (Bare G y)).erase x
  let O := (H \ M) \ ({x,y} : Finset (Fin 67))
  have hAcard : 4 ≤ A.card := by
    by_cases hyN : y ∈ H.filter (Bare G x)
    · change 4 ≤ ((H.filter (Bare G x)).erase y).card
      rw [card_erase_of_mem hyN]
      change 5 ≤ (H.filter (Bare G x)).card at hxHi
      omega
    · change 4 ≤ ((H.filter (Bare G x)).erase y).card
      rw [erase_eq_of_notMem hyN]
      change 5 ≤ (H.filter (Bare G x)).card at hxHi
      omega
  have hBcard : 4 ≤ B.card := by
    by_cases hxN : x ∈ H.filter (Bare G y)
    · change 4 ≤ ((H.filter (Bare G y)).erase x).card
      rw [card_erase_of_mem hxN]
      change 5 ≤ (H.filter (Bare G y)).card at hyHi
      omega
    · change 4 ≤ ((H.filter (Bare G y)).erase x).card
      rw [erase_eq_of_notMem hxN]
      change 5 ≤ (H.filter (Bare G y)).card at hyHi
      omega
  have hMsub : M ⊆ H := filter_subset _ _
  have hHm : (H \ M).card + M.card = 13 := by
    have hh := card_sdiff_add_card_inter H M
    rw [inter_eq_right.mpr hMsub,hH] at hh
    exact hh
  have hPairSub : ({x,y} : Finset (Fin 67)) ⊆ H \ M := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact mem_sdiff.mpr ⟨hxH,hxM⟩
    · exact mem_sdiff.mpr ⟨hyH,hyM⟩
  have hOcard : O.card ≤ 7 := by
    have hh := card_sdiff_add_card_inter (H \ M) ({x,y} : Finset (Fin 67))
    rw [inter_eq_right.mpr hPairSub] at hh
    have hPair : ({x,y} : Finset (Fin 67)).card = 2 := by simp [hxy]
    rw [hPair] at hh
    change O.card + 2 = (H \ M).card at hh
    change 4 ≤ M.card at hm
    omega
  have hAsub : A ⊆ O := by
    intro z hz
    have hzNeY := (mem_erase.mp hz).1
    obtain ⟨hzH,hxz⟩ := mem_filter.mp (mem_erase.mp hz).2
    have hzM : z ∉ M := by
      intro hzM
      exact (h.1 z hzH (mem_filter.mp hzM).2).1 x hxH hxz.1.symm
    have hzNeX : z ≠ x := hxz.1.ne.symm
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hzH,hzM⟩,by simp [hzNeX,hzNeY]⟩
  have hBsub : B ⊆ O := by
    intro z hz
    have hzNeX := (mem_erase.mp hz).1
    obtain ⟨hzH,hyz⟩ := mem_filter.mp (mem_erase.mp hz).2
    have hzM : z ∉ M := by
      intro hzM
      exact (h.1 z hzH (mem_filter.mp hzM).2).1 y hyH hyz.1.symm
    have hzNeY : z ≠ y := hyz.1.ne.symm
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hzH,hzM⟩,by simp [hzNeX,hzNeY]⟩
  have hDis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro z hzA hzB
    have hxz := (mem_filter.mp (mem_erase.mp hzA).2).2
    have hyz := (mem_filter.mp (mem_erase.mp hzB).2).2
    exact hxz.2 ⟨y,hAdj.symm,hyz.1⟩
  have hUnion := card_le_card (union_subset hAsub hBsub)
  rw [card_union_of_disjoint hDis] at hUnion
  omega

#print axioms four_marks_grade_ten_highs_independent
end Erdos151.Order67.AfterIsolation

/-! An existing grade-ten high leaves room for at most eight marks and tens. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem four_marks_and_grade_tens_at_most_eight
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (h : Conclusion G H)
    (hm : 4 ≤ (H.filter fun z => spokes G H z = 8).card)
    (x : Fin 67) (hxH : x ∈ H) (hx10 : bareDegree G x = 10) :
    (H.filter fun z => spokes G H z = 8).card +
      (H.filter fun z => bareDegree G z = 10).card ≤ 8 := by
  let M := H.filter fun z => spokes G H z = 8
  let T := H.filter fun z => bareDegree G z = 10
  let N := H.filter (Bare G x)
  have hxT : x ∈ T := mem_filter.mpr ⟨hxH,hx10⟩
  have hInd := four_marks_grade_ten_highs_independent ctx hH h hm
  have hDis : Disjoint M T := Finset.disjoint_left.mpr (fun z hzM hzT => by
    have hzH := (mem_filter.mp hzM).1
    have hz8 := (mem_filter.mp hzM).2
    have hz10 := (mem_filter.mp hzT).2
    have hh := marked_grade h z hzH hz8
    omega)
  have hUnionSub : M ∪ T ⊆ H := union_subset (filter_subset _ _) (filter_subset _ _)
  have hNsub : N ⊆ H \ (M ∪ T) := by
    intro y hy
    obtain ⟨hyH,hxy⟩ := mem_filter.mp hy
    have hyM : y ∉ M := by
      intro hyM
      exact (h.1 y hyH (mem_filter.mp hyM).2).1 x hxH hxy.1.symm
    have hyT : y ∉ T := fun hyT => hInd hxT hyT hxy.1.ne hxy.1
    exact mem_sdiff.mpr ⟨hyH,by simp [hyM,hyT]⟩
  have hCut := (h.2 x hxH).2 (by omega)
  have hSplit : bareDegree G x = spokes G H x + bareContacts G H x := by
    simpa [spokes,ElevenHighThirteen.lows,bareDegree,bareContacts] using
      (bareContacts_partition (I := univ) (H := H) (G := G) x).symm
  have hNcard : 5 ≤ N.card := by
    change 5 ≤ bareContacts G H x
    omega
  have hPart := card_sdiff_add_card_inter H (M ∪ T)
  rw [inter_eq_right.mpr hUnionSub,card_union_of_disjoint hDis,hH] at hPart
  have hBound := card_le_card hNsub
  change 4 ≤ M.card at hm
  change M.card + T.card ≤ 8
  omega

#print axioms four_marks_and_grade_tens_at_most_eight
end Erdos151.Order67.AfterIsolation

/-! With five marks and three tens, all tens share the five other highs. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem five_marks_three_tens_complete_high_crossing
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (h : Conclusion G H)
    (hm : (H.filter fun z => spokes G H z = 8).card = 5)
    (ht : (H.filter fun z => bareDegree G z = 10).card = 3)
    (x : Fin 67) (hxH : x ∈ H) (hx10 : bareDegree G x = 10) :
    spokes G H x = 5 ∧
      H.filter (Bare G x) =
        H \ ((H.filter fun z => spokes G H z = 8) ∪ (H.filter fun z => bareDegree G z = 10)) := by
  let M := H.filter fun z => spokes G H z = 8
  let T := H.filter fun z => bareDegree G z = 10
  let U := H \ (M ∪ T)
  let N := H.filter (Bare G x)
  have hxT : x ∈ T := mem_filter.mpr ⟨hxH,hx10⟩
  have hm4 : 4 ≤ (H.filter fun z => spokes G H z = 8).card := by omega
  have hInd := four_marks_grade_ten_highs_independent ctx hH h hm4
  have hDis : Disjoint M T := Finset.disjoint_left.mpr (fun z hzM hzT => by
    have hh := marked_grade h z (mem_filter.mp hzM).1 (mem_filter.mp hzM).2
    have hz10 := (mem_filter.mp hzT).2
    omega)
  have hUnionSub : M ∪ T ⊆ H := union_subset (filter_subset _ _) (filter_subset _ _)
  have hUcard : U.card = 5 := by
    have hh := card_sdiff_add_card_inter H (M ∪ T)
    rw [inter_eq_right.mpr hUnionSub,card_union_of_disjoint hDis,hH] at hh
    change U.card + (M.card + T.card) = 13 at hh
    change M.card = 5 at hm
    change T.card = 3 at ht
    omega
  have hNsub : N ⊆ U := by
    intro y hy
    obtain ⟨hyH,hxy⟩ := mem_filter.mp hy
    have hyM : y ∉ M := by
      intro hyM
      exact (h.1 y hyH (mem_filter.mp hyM).2).1 x hxH hxy.1.symm
    have hyT : y ∉ T := fun hyT => hInd hxT hyT hxy.1.ne hxy.1
    exact mem_sdiff.mpr ⟨hyH,by simp [hyM,hyT]⟩
  have hCut := (h.2 x hxH).2 (by omega)
  have hSplit : bareDegree G x = spokes G H x + bareContacts G H x := by
    simpa [spokes,ElevenHighThirteen.lows,bareDegree,bareContacts] using
      (bareContacts_partition (I := univ) (H := H) (G := G) x).symm
  have hNlower : 5 ≤ N.card := by change 5 ≤ bareContacts G H x; omega
  have hNcard := card_le_card hNsub
  have hEq : N = U := eq_of_subset_of_card_le hNsub (by omega)
  have hx5 : spokes G H x = 5 := by
    have hNC : N.card = 5 := by omega
    change bareContacts G H x = 5 at hNC
    omega
  exact ⟨hx5,hEq⟩

#print axioms five_marks_three_tens_complete_high_crossing
end Erdos151.Order67.AfterIsolation

/-! Five isolated marks force a (10,5) bare row to a saturated twelve. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint exists_endpoint)
open TwelveHighUpper (bare_row_independent omitted_of_positive_low_contacts)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}

theorem five_marks_grade_ten_five_endpoint_saturated
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h : Conclusion G H) (hGrade : ∀ y ∈ H, bareDegree G y ≤ 9 + (7 - spokes G H y))
    (hm : (H.filter fun y => spokes G H y = 8).card = 5)
    (hxH : x ∈ H) (hx10 : bareDegree G x = 10) (hx5 : spokes G H x = 5) :
    ∃ e : Endpoint G H (bareRow G x), e.J.card = 12 ∧ e.width = 9 ∧ e.markCount = 4 ∧
      e.retainedLow x = 3 ∧ e.deficit + e.lowExcess ≤ 1 ∧
      ((bareRow G x ∩ H) \ e.J).card = 0 ∧ 90 ≤ e.raw ∧ e.raw ≤ 93 := by
  obtain ⟨e⟩ := exists_endpoint (G := G) (H := H) (bare_row_independent x)
  obtain ⟨hSize,hWidth,hRet,hContact⟩ := e.bare_row_bounds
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
  have hMarks : e.marks.card = 5 := hm
  have hFloor := e.floor_cases (by omega) hAlpha
  have hForced : e.J.card = 12 ∧ e.markCount = 4 ∧ e.deficit + e.lowExcess ≤ 1 := by
    rcases hFloor with ⟨hn,hf⟩ | ⟨hn,hf⟩ | ⟨hn,hf⟩ | ⟨hn,hf⟩ <;> omega
  have hGradeDisc (y : Fin 67) (hy : y ∈ H) :
      bareDegree G y + (if spokes G H y = 8 then 1 else 0) ≤
        9 + (7 - spokes G H y) := by
    by_cases hy8 : spokes G H y = 8
    · simp [hy8,marked_grade h y hy hy8]
    · simpa [hy8] using hGrade y hy
  have hRaw := (e.discounted_raw ctx hGradeDisc).1
  have hRoot := e.raw_root_floor ctx hxH hxO
  have hF84 : e.floor = 84 := by simp [Endpoint.floor,hForced.1]
  rw [hF84] at hRoot
  have hPart := card_sdiff_add_card_inter e.J H
  change (e.J \ H).card + e.width = e.J.card at hPart
  have hRetCap : e.retainedLow x ≤ (e.J \ H).card := card_filter_le _ _
  refine ⟨e,hForced.1,?_,hForced.2.1,?_,hForced.2.2,?_,?_,?_⟩ <;> omega

#print axioms five_marks_grade_ten_five_endpoint_saturated
end Erdos151.Order67.AfterIsolation
