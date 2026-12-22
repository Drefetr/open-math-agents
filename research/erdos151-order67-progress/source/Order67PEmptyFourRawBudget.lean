import Order67PEmptyFourElevenSix
import Order67PEmptyFourTwelveFive

/-! A refined raw grade estimate in the four-hub empty-P case. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_four_triple_raw_grade_budget
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4) :
    let U := H.filter fun x => spokes G H x = 8
    let δ := ∑ x ∈ I ∩ H, (7 - spokes G H x)
    3 * (∑ x ∈ I, bareDegree G x) + 3 * (I ∩ U).card ≤
      15 * I.card + 15 * (I ∩ H).card + 2 * δ := by
  let U := H.filter fun x => spokes G H x = 8
  let S := I ∩ H
  have hHigh (x : Fin 67) (hx : x ∈ S) :
      3 * bareDegree G x + 3 * (if x ∈ U then 1 else 0) ≤ 30 + 2 * (7 - spokes G H x) := by
    have hxH := (mem_inter.mp hx).2
    by_cases hU : x ∈ U
    · have hs := (mem_filter.mp hU).2
      have hb := noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP hxH hs
      simp [hU, hs]
      omega
    · rw [if_neg hU, mul_zero, add_zero]
      have h17 := noP_grade_add_spokes_le_seventeen hG hNo14 hH hLow hSpokes hAlpha hP hxH
      have h13 := noP_bare_grade_ne_thirteen hG hNo14 hH hLow hSpokes hAlpha hP hxH
      have hBound := (bare_degree_le_independence_number G x).trans_eq hAlpha
      by_cases h12 : bareDegree G x = 12
      · have h4 := noP_four_grade_twelve_spokes_le_four hG hNo14 hH hLow hSpokes hAlpha hP hCount hxH h12
        omega
      · by_cases h11 : bareDegree G x = 11
        · have h6 : spokes G H x ≠ 6 := fun he =>
            noP_four_no_eleven_six hG hNo14 hH hLow hSpokes hAlpha hP hCount hxH he h11
          omega
        · omega
  have hSum := sum_le_sum hHigh
  have hSel : S.filter (fun x => x ∈ U) = I ∩ U := by
    ext x
    simp only [S, U, mem_filter, mem_inter]
    tauto
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    ← sum_filter, hSel, sum_const, smul_eq_mul, mul_one, sum_const, smul_eq_mul, ← mul_sum] at hSum
  have hL := sum_le_sum (s := I \ H) (fun x hx => hLow x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hL
  have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ I from inter_subset_left)
  change (∑ x ∈ I \ (I ∩ H), bareDegree G x) + (∑ x ∈ S, bareDegree G x) =
    ∑ x ∈ I, bareDegree G x at hSplit
  rw [sdiff_inter_self_left] at hSplit
  have hPart := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hPart
  change 3 * (∑ x ∈ I, bareDegree G x) + 3 * (I ∩ U).card ≤
    15 * I.card + 15 * S.card + 2 * (∑ x ∈ S, (7 - spokes G H x))
  omega

#print axioms noP_four_triple_raw_grade_budget
end Erdos151.Order67.ThirteenHighThirteen
