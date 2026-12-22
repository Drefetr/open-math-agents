import Order67ThirteenHighTwelveFewMarksEleven
import Order67ThirteenHighTwelveLocalEndpointBudget
import Order67ThirteenHighTwelveLocalEndpoint

/-! A three-mark (11,2) high sees every other unmarked high by a bare edge. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open RankTwelveCrossing (flipBare)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}

theorem three_marks_eleven_two_high_geometry
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (h : Conclusion G H)
    (hm : (H.filter fun z => spokes G H z = 8).card = 3)
    (hxH : x ∈ H) (hx11 : bareDegree G x = 11) (hx2 : spokes G H x = 2) :
    bareRow G x ∩ H = (H \ (H.filter fun z => spokes G H z = 8)).erase x ∧
    ∀ y ∈ bareRow G x ∩ H, bareContacts G H y = 1 ∧ bareDegree G y ≤ 8 := by
  let M := H.filter fun z => spokes G H z = 8
  let A := bareRow G x ∩ H
  let U := (H \ M).erase x
  have hxM : x ∉ M := by
    intro hxM
    have hh := (mem_filter.mp hxM).2
    omega
  have hxU : x ∈ H \ M := mem_sdiff.mpr ⟨hxH,hxM⟩
  have hMsub : M ⊆ H := filter_subset _ _
  have hHdiff : (H \ M).card = 10 := by
    rw [card_sdiff_of_subset hMsub,hH]
    change M.card = 3 at hm
    omega
  have hUcard : U.card = 9 := by
    change ((H \ M).erase x).card = 9
    rw [card_erase_of_mem hxU,hHdiff]
  have hAcard : A.card = 9 := by
    have hh := (ManyHigh.bare_row_cut (G := G) (H := H) x).1
    change A.card + spokes G H x = bareDegree G x at hh
    omega
  have hSub : A ⊆ U := by
    intro y hy
    have hyRow := (mem_inter.mp hy).1
    have hyH := (mem_inter.mp hy).2
    have hxy := (mem_filter.mp hyRow).2
    have hyM : y ∉ M := by
      intro hyM
      exact (h.1 y hyH (mem_filter.mp hyM).2).1 x hxH hxy.1.symm
    exact mem_erase.mpr ⟨hxy.1.ne.symm,mem_sdiff.mpr ⟨hyH,hyM⟩⟩
  have hEq : A = U := eq_of_subset_of_card_le hSub (by omega)
  refine ⟨hEq,?_⟩
  intro y hyA
  have hyH := (mem_inter.mp hyA).2
  have hxy := (mem_filter.mp (mem_inter.mp hyA).1).2
  have hHighSub : H.filter (Bare G y) ⊆ ({x} : Finset (Fin 67)) := by
    intro z hz
    obtain ⟨hzH,hyz⟩ := mem_filter.mp hz
    by_contra hzx
    have hzx' : z ≠ x := by simpa using hzx
    have hzM : z ∉ M := by
      intro hzM
      exact (h.1 z hzH (mem_filter.mp hzM).2).1 y hyH hyz.1.symm
    have hzU : z ∈ U := mem_erase.mpr ⟨hzx',mem_sdiff.mpr ⟨hzH,hzM⟩⟩
    have hzA : z ∈ A := hEq.symm ▸ hzU
    have hxz := (mem_filter.mp (mem_inter.mp hzA).1).2
    exact hxy.2 ⟨z,hxz.1.symm,hyz.1.symm⟩
  have hHigh : bareContacts G H y = 1 := by
    have hh := card_le_card hHighSub
    have hPos : 0 < bareContacts G H y := card_pos.mpr ⟨x,mem_filter.mpr ⟨hxH,flipBare hxy⟩⟩
    simp only [card_singleton] at hh
    change bareContacts G H y ≤ 1 at hh
    omega
  have hyA' : y ∈ A := hyA
  have hyU : y ∈ U := hEq ▸ hyA'
  have hyM : y ∉ M := (mem_sdiff.mp (mem_erase.mp hyU).2).2
  have hy8 : spokes G H y ≠ 8 := fun hc => hyM (mem_filter.mpr ⟨hyH,hc⟩)
  have hyCap := ctx.spokesCap y hyH
  have hSplit : bareDegree G y = spokes G H y + bareContacts G H y := by
    simpa [spokes,ElevenHighThirteen.lows,bareDegree,bareContacts] using
      (bareContacts_partition (I := univ) (H := H) (G := G) y).symm
  exact ⟨hHigh,by omega⟩

#print axioms three_marks_eleven_two_high_geometry
end Erdos151.Order67.AfterIsolation

/- A three-mark (11,2) root yields an old (8,7) high leaf. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint exists_endpoint)
open TwelveHighUpper (bare_row_independent omitted_of_positive_low_contacts)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}

theorem three_marks_eleven_two_has_eight_seven_leaf
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h : Conclusion G H) (hm : (H.filter fun z => spokes G H z = 8).card = 3)
    (hxH : x ∈ H) (hx11 : bareDegree G x = 11) (hx2 : spokes G H x = 2) :
    ∃ p ∈ bareRow G x ∩ H, bareDegree G p = 8 ∧ spokes G H p = 7 := by
  have hGeom := three_marks_eleven_two_high_geometry ctx hH h hm hxH hx11 hx2
  obtain ⟨e⟩ := exists_endpoint (G := G) (H := H) (bare_row_independent x)
  obtain ⟨hSize,hWidth,hRet,hContact⟩ := e.bare_row_bounds
  have hMax := e.independent.card_le_indepNum.trans_eq hAlpha
  have hMarks0 : (bareRow G x ∩ e.marks).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    have hzRow := (mem_inter.mp hz).1
    have hzM := (mem_inter.mp hz).2
    have hxz := (mem_filter.mp hzRow).2
    exact (h.1 z (mem_filter.mp hzM).1 (mem_filter.mp hzM).2).1 x hxH hxz.1.symm
  have hMarkGrowth := enlargement_chain_high_count (H := e.marks) e.chain.toEnlargementChain
  change e.markCount + ((bareRow G x ∩ e.marks) \ e.J).card ≤
    (bareRow G x ∩ e.marks).card + 2 * e.steps at hMarkGrowth
  have hxO : x ∉ e.J := omitted_of_positive_low_contacts e.independent (by
    change 0 < e.retainedLow x
    omega)
  have hIso (z : Fin 67) (hzH : z ∈ H) (hz8 : spokes G H z = 8) : bareContacts G H z = 0 := by
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr (fun t ht =>
      (h.1 z hzH hz8).1 t (mem_filter.mp ht).1 (mem_filter.mp ht).2.1)
  have hBudget := e.isolated_budget ctx hH hIso hxH hxO
  have hx8 : spokes G H x ≠ 8 := by omega
  rw [if_neg hx8] at hBudget
  have hMarks : e.marks.card = 3 := hm
  have hFloor := e.floor_cases (by omega) hAlpha
  have hForced : e.J.card = 12 ∧ e.steps = 1 ∧ e.markCount = 2 := by
    rcases hFloor with ⟨hn,hf⟩ | ⟨hn,hf⟩ | ⟨hn,hf⟩ | ⟨hn,hf⟩ <;> omega
  let A := bareRow G x
  let M := e.J ∩ e.marks
  let N := e.J \ A
  have hSub : M ⊆ N := by
    intro z hz
    have hzJ := (mem_inter.mp hz).1
    have hzM := (mem_inter.mp hz).2
    have hzA : z ∉ A := by
      intro hzA
      have hxz := (mem_filter.mp hzA).2
      exact (h.1 z (mem_filter.mp hzM).1 (mem_filter.mp hzM).2).1 x hxH hxz.1.symm
    exact mem_sdiff.mpr ⟨hzJ,hzA⟩
  have hNew := (enlargement_chain_bounds e.chain.toEnlargementChain).2.2
  change N.card ≤ 2 * e.steps at hNew
  have hMcard : M.card = 2 := hForced.2.2
  have hEq : M = N := eq_of_subset_of_card_le hSub (by omega)
  have hEach8 (z : Fin 67) (hz : z ∈ e.J ∩ H) : bareDegree G z ≤ 8 := by
    have hzJ := (mem_inter.mp hz).1
    have hzH := (mem_inter.mp hz).2
    by_cases hz8 : spokes G H z = 8
    · have hh := marked_grade h z hzH hz8
      omega
    · have hzA : z ∈ A := by
        by_contra hzA
        have hzN : z ∈ N := mem_sdiff.mpr ⟨hzJ,hzA⟩
        have hzM : z ∈ M := hEq.symm ▸ hzN
        exact hz8 (mem_filter.mp (mem_inter.mp hzM).2).2
      exact (hGeom.2 z (mem_inter.mpr ⟨hzA,hzH⟩)).2
  have hCap := independent_bare_sum_high_low_cap ctx.lowGrade (I := e.J) (r := 8) hEach8
  change e.raw ≤ 5 * (e.J \ H).card + 8 * e.width at hCap
  have hPart := card_sdiff_add_card_inter e.J H
  change (e.J \ H).card + e.width = e.J.card at hPart
  have hRoot := e.raw_root_floor ctx hxH hxO
  have hF84 : e.floor = 84 := by simp [Endpoint.floor,hForced.1]
  rw [hF84] at hRoot
  have hW : e.width = 11 := by omega
  have hRaw : 92 ≤ e.raw := by omega
  have hExists : ∃ p ∈ A ∩ H, bareDegree G p = 8 := by
    by_contra! hNo
    let S := e.J ∩ H
    let w (z : Fin 67) := if spokes G H z = 8 then 1 else 0
    have hEach7 (z : Fin 67) (hz : z ∈ S) : bareDegree G z ≤ 7 + w z := by
      have hzJ := (mem_inter.mp hz).1
      have hzH := (mem_inter.mp hz).2
      by_cases hz8 : spokes G H z = 8
      · simp [w,hz8,marked_grade h z hzH hz8]
      · have hzA : z ∈ A := by
          by_contra hzA
          have hzN : z ∈ N := mem_sdiff.mpr ⟨hzJ,hzA⟩
          have hzM : z ∈ M := hEq.symm ▸ hzN
          exact hz8 (mem_filter.mp (mem_inter.mp hzM).2).2
        have hh := (hGeom.2 z (mem_inter.mpr ⟨hzA,hzH⟩)).2
        have hn8 := hNo z (mem_inter.mpr ⟨hzA,hzH⟩)
        simp [w,hz8]
        omega
    have hSum := sum_le_sum hEach7
    have hFilter : S.filter (fun z => spokes G H z = 8) = e.J ∩ e.marks := by
      ext z
      simp [S,Endpoint.marks,and_assoc]
    have hwSum : (∑ z ∈ S, w z) = e.markCount := by
      dsimp [w]
      rw [← sum_filter,hFilter,sum_const,smul_eq_mul,mul_one]
      rfl
    rw [sum_add_distrib,sum_const,smul_eq_mul,hwSum] at hSum
    have hRawBase := ctx.raw_partition_bound e.J
    change e.raw ≤ 5 * (e.J \ H).card + ∑ z ∈ S, bareDegree G z at hRawBase
    have hScard : S.card = e.width := rfl
    omega
  obtain ⟨p,hpA,hp8⟩ := hExists
  have hpHigh := (hGeom.2 p hpA).1
  have hpSplit : bareDegree G p = spokes G H p + bareContacts G H p := by
    simpa [spokes,ElevenHighThirteen.lows,bareDegree,bareContacts] using
      (bareContacts_partition (I := univ) (H := H) (G := G) p).symm
  exact ⟨p,hpA,hp8,by omega⟩

#print axioms three_marks_eleven_two_has_eight_seven_leaf
end Erdos151.Order67.AfterIsolation

/- The old grade-eleven high cannot be lost from the (8,7) leaf probe. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open RankTwelveCrossing (flipBare)
open LocalEndpoint (Endpoint)
open TwelveHighUpper (omitted_of_positive_low_contacts)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x p : Fin 67}

theorem three_marks_eleven_two_leaf_probe_retains_eleven
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h : Conclusion G H) (hm : (H.filter fun z => spokes G H z = 8).card = 3)
    (hxH : x ∈ H) (hx11 : bareDegree G x = 11) (hx2 : spokes G H x = 2)
    (hp : p ∈ bareRow G x ∩ H) (hp8 : bareDegree G p = 8) (hp7 : spokes G H p = 7)
    (e : Endpoint G H (bareRow G p)) : x ∈ e.J := by
  by_contra hxJ
  have hGeom := three_marks_eleven_two_high_geometry ctx hH h hm hxH hx11 hx2
  have hpx : Bare G p x := flipBare (mem_filter.mp (mem_inter.mp hp).1).2
  have hpH := (mem_inter.mp hp).2
  have hxOld : x ∈ bareRow G p ∩ H := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hpx⟩,hxH⟩
  have hCut := (ManyHigh.bare_row_cut (G := G) (H := H) p).1
  have hOldCard : (bareRow G p ∩ H).card = 1 := by omega
  have hLost : 1 ≤ ((bareRow G p ∩ H) \ e.J).card :=
    card_pos.mpr ⟨x,mem_sdiff.mpr ⟨hxOld,hxJ⟩⟩
  obtain ⟨hSize,hWidth,hRet,hContact⟩ := e.bare_row_bounds
  have hMax := e.independent.card_le_indepNum.trans_eq hAlpha
  have hpO : p ∉ e.J := omitted_of_positive_low_contacts e.independent (by
    change 0 < e.retainedLow p
    omega)
  have hEach (y : Fin 67) (hy : y ∈ e.J ∩ H) : bareDegree G y ≤ 8 := by
    have hyJ := (mem_inter.mp hy).1
    have hyH := (mem_inter.mp hy).2
    have hyx : y ≠ x := fun he => hxJ (he ▸ hyJ)
    by_cases hy8 : spokes G H y = 8
    · have hh := marked_grade h y hyH hy8
      omega
    · have hyM : y ∉ H.filter (fun z => spokes G H z = 8) := by simp [hy8]
      have hyU : y ∈ (H \ (H.filter fun z => spokes G H z = 8)).erase x :=
        mem_erase.mpr ⟨hyx,mem_sdiff.mpr ⟨hyH,hyM⟩⟩
      have hyOld : y ∈ bareRow G x ∩ H := hGeom.1.symm ▸ hyU
      exact (hGeom.2 y hyOld).2
  have hCap := independent_bare_sum_high_low_cap ctx.lowGrade (I := e.J) (r := 8) hEach
  change e.raw ≤ 5 * (e.J \ H).card + 8 * e.width at hCap
  have hPart := card_sdiff_add_card_inter e.J H
  change (e.J \ H).card + e.width = e.J.card at hPart
  have hRoot := e.raw_root_floor ctx hpH hpO
  have hLostSteps : ((bareRow G p ∩ H) \ e.J).card ≤ e.steps := by
    exact (card_le_card (sdiff_subset_sdiff_left e.J inter_subset_left)).trans
      (enlargement_chain_bounds e.chain.toEnlargementChain).2.1
  have hFloor := e.floor_cases (by omega) hAlpha
  rcases hFloor with ⟨hn,hf⟩ | ⟨hn,hf⟩ | ⟨hn,hf⟩ | ⟨hn,hf⟩ <;> omega

#print axioms three_marks_eleven_two_leaf_probe_retains_eleven
end Erdos151.Order67.AfterIsolation
