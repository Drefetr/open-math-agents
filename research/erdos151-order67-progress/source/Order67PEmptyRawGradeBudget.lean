import Order67ThirteenHighThirteenPEmptyBounds

/-! The raw grade estimate used in the nine- and ten-hub empty-P cases. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_double_raw_grade_budget_of_selected_caps
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hGrade : ∀ v ∈ I ∩ H, bareDegree G v ≤ 11)
    (hNear : ∀ v ∈ I ∩ H, 6 ≤ spokes G H v → bareDegree G v ≤ 10) :
    let U := H.filter fun x => spokes G H x = 8
    let δ := ∑ x ∈ I ∩ H, (7 - spokes G H x)
    2 * (∑ x ∈ I, bareDegree G x) + 2 * (I ∩ U).card ≤
      10 * I.card + 10 * (I ∩ H).card + δ := by
  let U := H.filter fun x => spokes G H x = 8
  let S := I ∩ H
  have hHigh (x : Fin 67) (hx : x ∈ S) :
      2 * bareDegree G x + 2 * (if x ∈ U then 1 else 0) ≤ 20 + (7 - spokes G H x) := by
    have hxH := (mem_inter.mp hx).2
    by_cases hU : x ∈ U
    · have hs := (mem_filter.mp hU).2
      have hb := noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP hxH hs
      simp [hU, hs]
      omega
    · rw [if_neg hU, mul_zero, add_zero]
      by_cases hs : 6 ≤ spokes G H x
      · have := hNear x hx hs
        omega
      · have := hGrade x hx
        omega
  have hSum := sum_le_sum hHigh
  have hSel : S.filter (fun x => x ∈ U) = I ∩ U := by
    ext x
    simp only [S, U, mem_filter, mem_inter]
    tauto
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    ← sum_filter, hSel, sum_const, smul_eq_mul, mul_one, sum_const, smul_eq_mul] at hSum
  have hL := sum_le_sum (s := I \ H) (fun x hx => hLow x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hL
  have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ I from inter_subset_left)
  change (∑ x ∈ I \ (I ∩ H), bareDegree G x) + (∑ x ∈ S, bareDegree G x) =
    ∑ x ∈ I, bareDegree G x at hSplit
  rw [sdiff_inter_self_left] at hSplit
  have hPart := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hPart
  change 2 * (∑ x ∈ I, bareDegree G x) + 2 * (I ∩ U).card ≤
    10 * I.card + 10 * S.card + ∑ x ∈ S, (7 - spokes G H x)
  omega

open Classical in
theorem noP_double_raw_grade_budget
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 11)
    (hNear : ∀ v ∈ H, 6 ≤ spokes G H v → bareDegree G v ≤ 10) :
    let U := H.filter fun x => spokes G H x = 8
    let δ := ∑ x ∈ I ∩ H, (7 - spokes G H x)
    2 * (∑ x ∈ I, bareDegree G x) + 2 * (I ∩ U).card ≤
      10 * I.card + 10 * (I ∩ H).card + δ :=
  noP_double_raw_grade_budget_of_selected_caps hG hNo14 hH hLow hSpokes hAlpha hP
    (fun x hx => hGrade x (mem_inter.mp hx).2)
    (fun x hx => hNear x (mem_inter.mp hx).2)

#print axioms noP_double_raw_grade_budget

end Erdos151.Order67.ThirteenHighThirteen