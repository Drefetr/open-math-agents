import Order67ThirteenHighTwelveElevenThreeLocalNoALeafElevenTight

/-! Near-leaf eleven sets are impossible in the no-A unique-hub branch. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (omitted_of_positive_low_contacts)

open Classical in
theorem rank_twelve_eleven_three_unique_hub_no_a_near_leaf_eleven_impossible
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10)
    (hNoA : ∀ y ∈ bareRow G u ∩ H, ¬ (bareDegree G y = 9 ∧ spokes G H y = 7))
    (hNoTen : ∀ y ∈ bareRow G u ∩ H, bareDegree G y ≠ 10)
    (hqS : q ∈ bareRow G u ∩ H)
    (hI : G.IsIndepSet I) (hI11 : I.card = 11)
    (hWidth : (I ∩ H).card ≤ 6) (hRet : 4 ≤ bareContacts G (I \ H) q) : False := by
  let B := bareRow G u
  let S := B ∩ H
  let W := (H \ B).erase u
  let T := I ∩ H
  let R := T ∩ S
  have hqH := (mem_inter.mp hqS).2
  have hqu : q ≠ u := Ne.symm (mem_filter.mp (mem_inter.mp hqS).1).2.1.ne
  have hTight := rank_twelve_eleven_three_unique_hub_no_a_near_leaf_eleven_tight c hH hAlpha hSpokes
    huH hu11 hu3 hUnique hNoA hNoTen hqH hI hI11 hWidth hRet
  have hT6 : T.card = 6 := hTight.1
  have huI := hTight.2.2.1
  have huCap : bareContacts G I u ≤ 2 := hTight.2.2.2 u huI hqu.symm
  have hR2 : R.card ≤ 2 := by
    have hs : R ⊆ I.filter (Bare G u) := by
      intro x hx
      have hxT := (mem_inter.mp hx).1
      have hxS := (mem_inter.mp hx).2
      exact mem_filter.mpr ⟨(mem_inter.mp hxT).1, (mem_filter.mp (mem_inter.mp hxS).1).2⟩
    have hh := card_le_card hs
    change R.card ≤ bareContacts G I u at hh
    omega
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hS8 : S.card = 8 := by
    have hh := (bare_row_cut (G := G) (H := H) u).1
    change S.card + spokes G H u = bareDegree G u at hh
    omega
  have hOutside : (H \ B).card = 5 := by
    have hh := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hS8, hH] at hh
    omega
  have hW4 : W.card = 4 := by
    change ((H \ B).erase u).card = 4
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨huH, huB⟩), hOutside]
  have hOutSub : T \ S ⊆ W := by
    intro x hx
    have hxT := (mem_sdiff.mp hx).1
    have hxI := (mem_inter.mp hxT).1
    have hxH := (mem_inter.mp hxT).2
    have hxB : x ∉ B := fun h => (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨h, hxH⟩)
    have hxu : x ≠ u := fun he => huI (he ▸ hxI)
    exact mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨hxH, hxB⟩⟩
  have hPartT := card_sdiff_add_card_inter T S
  change (T \ S).card + R.card = T.card at hPartT
  have hOutEq : T \ S = W := eq_of_subset_of_card_le hOutSub (by omega)
  have hWIn : W ⊆ I := by
    intro x hx
    have hxT : x ∈ T := (mem_sdiff.mp (hOutEq.symm ▸ hx)).1
    exact (mem_inter.mp hxT).1
  have hWInd : G.IsIndepSet W := fun x hx y hy hxy hAdj => hI (hWIn hx) (hWIn hy) hxy hAdj
  have hCross := rank_twelve_eleven_three_local_row_without_nine_seven_exact_crossings c hH hAlpha hSpokes
    huH hu11 hu3 hNoA
  have hWGrade : ∀ x ∈ W, bareDegree G x ≤ 8 := by
    intro x hxW
    have hxH := (mem_sdiff.mp (mem_of_mem_erase hxW)).1
    have hxB := (mem_sdiff.mp (mem_of_mem_erase hxW)).2
    have hxu := ne_of_mem_erase hxW
    have hSub : H.filter (Bare G x) ⊆ S.filter (Bare G x) := by
      intro y hy
      have hyH := (mem_filter.mp hy).1
      have hxy := (mem_filter.mp hy).2
      have hyu : y ≠ u := by
        intro he
        subst y
        exact hxB (mem_filter.mpr ⟨mem_univ _, ⟨hxy.1.symm, fun ⟨z, huz, hxz⟩ => hxy.2 ⟨z, hxz, huz⟩⟩⟩)
      have hyB : y ∈ B := by
        by_contra hn
        have hyW : y ∈ W := mem_erase.mpr ⟨hyu, mem_sdiff.mpr ⟨hyH, hn⟩⟩
        exact hWInd hxW hyW hxy.1.ne hxy.1
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨hyB, hyH⟩, hxy⟩
    have hHigh2 := card_le_card hSub
    change bareContacts G H x ≤ bareContacts G S x at hHigh2
    have hOld2 : bareContacts G S x = 2 := hCross.2 x hxW
    have hCut := (bare_row_cut (G := G) (H := H) x).1
    have hCut2 := (bare_row_cut (G := G) (H := H) x).2
    change (bareRow G x ∩ H).card + spokes G H x = bareDegree G x at hCut
    change (bareRow G x ∩ H).card = bareContacts G H x at hCut2
    have hGrade := rank_twelve_eleven_three_unique_hub_no_a_no_old_ten_external_grade_le_nine c hH hAlpha hSpokes
      huH hu11 hu3 hUnique hNoA hNoTen hxW
    have hsCap := hSpokes x hxH
    by_contra! hn
    have hx9 : bareDegree G x = 9 := by omega
    have hx7 : spokes G H x = 7 := by omega
    exact rank_twelve_eleven_three_unique_hub_no_a_no_old_ten_no_external_nine_seven c hH hAlpha hSpokes
      huH hu11 hu3 hUnique hNoA hNoTen hxW hx9 hx7
  have hEach : ∀ x ∈ T, bareDegree G x + (if x ∈ W then 1 else 0) ≤ 9 := by
    intro x hx
    have hxI := (mem_inter.mp hx).1
    have hxH := (mem_inter.mp hx).2
    have hxu : x ≠ u := fun he => huI (he ▸ hxI)
    by_cases hxW : x ∈ W
    · have hh := hWGrade x hxW
      simp only [hxW, ite_true]
      omega
    · have hh := rank_twelve_eleven_three_unique_hub_no_a_no_old_ten_grade_cap c hH hAlpha hSpokes
        huH hu11 hu3 hUnique hNoA hNoTen hxH hxu
      simp [hxW, hh]
  have hHigh := sum_le_sum hEach
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter] at hHigh
  simp only [sum_const, smul_eq_mul, mul_one] at hHigh
  have hWSub : W ⊆ T.filter (· ∈ W) := by
    intro x hx
    have hxH := (mem_sdiff.mp (mem_of_mem_erase hx)).1
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨hWIn hx, hxH⟩, hx⟩
  have hWCount := card_le_card hWSub
  rw [hW4] at hWCount
  have hLow := sum_le_sum (s := I \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter I H
  change (I \ H).card + T.card = I.card at hCards
  have hPart := sum_sdiff (f := fun x => bareDegree G x) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ I \ H, bareDegree G x) + (∑ x ∈ T, bareDegree G x) = _ at hPart
  have hRaw76 := hTight.2.1
  omega

#print axioms rank_twelve_eleven_three_unique_hub_no_a_near_leaf_eleven_impossible
end Erdos151.Order67
