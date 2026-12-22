import Order67ThirteenHighTwelveElevenThreeLocalBudget

/-! Equality structure when the local (11,3) row has no (9,7) high. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
/-- If no old high has type (9,7), the local row saturates its deficit,
grade, and external-crossing budgets. -/
theorem rank_twelve_eleven_three_local_row_without_nine_seven_saturates
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hNoA : ∀ x ∈ bareRow G u ∩ H, ¬ (bareDegree G x = 9 ∧ spokes G H x = 7)) :
    let S := bareRow G u ∩ H
    let W := (H \ bareRow G u).erase u
    (∑ x ∈ S, (7 - spokes G H x)) = 4 ∧
    (∀ x ∈ S, bareDegree G x = 8 + (7 - spokes G H x)) ∧
    ∀ x ∈ W, 2 ≤ bareContacts G S x := by
  let B := bareRow G u
  let S := B ∩ H
  let W := (H \ B).erase u
  have hCut := (bare_row_cut (G := G) (H := H) u).1
  change S.card + spokes G H u = bareDegree G u at hCut
  have hS8 : S.card = 8 := by omega
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hOutside : (H \ B).card = 5 := by
    have hc := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hS8, hH] at hc
    omega
  have hW4 : W.card = 4 := by
    change ((H \ B).erase u).card = 4
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨huH, huB⟩), hOutside]
  have hBudget := rank_twelve_eleven_three_local_row_budget c hH hAlpha hSpokes huH hu11 hu3
  change (∑ x ∈ S, (7 - spokes G H x)) ≤ 4 ∧
    68 ≤ (∑ x ∈ S, bareDegree G x) ∧
    4 + (∑ x ∈ S, (7 - spokes G H x)) ≤ ∑ x ∈ W, min (bareContacts G S x) 2 at hBudget
  have hEach : ∀ x ∈ S, bareDegree G x ≤ 8 + (7 - spokes G H x) := by
    intro x hx
    have hxH := (mem_inter.mp hx).2
    have hux := (mem_filter.mp (mem_inter.mp hx).1).2
    have hGrade := rank_twelve_eleven_three_neighbor_grade_le_ten c hH hAlpha hSpokes
      huH hu11 hu3 hxH hux
    have hs := hSpokes x hxH
    by_cases hs7 : spokes G H x = 7
    · have h7cap : bareDegree G x ≤ 9 := by
        by_contra! hh
        have he10 : bareDegree G x = 10 := by omega
        have hc := rank_twelve_grade_ten_spokes_le_six c hH hAlpha hSpokes hxH he10
        omega
      have hn := hNoA x hx
      omega
    · by_cases hs6 : spokes G H x = 6
      · have hn10 : bareDegree G x ≠ 10 := fun hx10 =>
          rank_twelve_eleven_three_no_ten_six_neighbor c hH hAlpha hSpokes
            huH hu11 hu3 hxH hux hx10 hs6
        omega
      · omega
  have hSum := sum_le_sum hEach
  rw [sum_add_distrib, sum_const, smul_eq_mul, hS8] at hSum
  have hDelta : (∑ x ∈ S, (7 - spokes G H x)) = 4 := by omega
  have hEqSum : (∑ x ∈ S, bareDegree G x) = ∑ x ∈ S, (8 + (7 - spokes G H x)) := by
    rw [sum_add_distrib, sum_const, smul_eq_mul, hS8]
    omega
  have hPoint := (sum_eq_sum_iff_of_le hEach).mp hEqSum
  have hCrossEach : ∀ x ∈ W, min (bareContacts G S x) 2 ≤ 2 := fun _ _ => min_le_right _ _
  have hCrossSum := sum_le_sum hCrossEach
  rw [sum_const, smul_eq_mul, hW4] at hCrossSum
  have hCrossEq : (∑ x ∈ W, min (bareContacts G S x) 2) = ∑ _x ∈ W, 2 := by
    simp only [sum_const, smul_eq_mul, hW4]
    omega
  have hCrossPoint := (sum_eq_sum_iff_of_le hCrossEach).mp hCrossEq
  refine ⟨hDelta, hPoint, ?_⟩
  intro x hx
  have hh := hCrossPoint x hx
  change min (bareContacts G S x) 2 = 2 at hh
  change 2 ≤ bareContacts G S x
  omega

#print axioms rank_twelve_eleven_three_local_row_without_nine_seven_saturates
end Erdos151.Order67
