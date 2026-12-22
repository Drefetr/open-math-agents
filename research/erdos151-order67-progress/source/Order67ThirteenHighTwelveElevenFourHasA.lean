import Order67ThirteenHighTwelveElevenFourLocalBudget

/-! Every (11,4) hub has an old (9,7) high. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_eleven_four_has_old_nine_seven
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu4 : spokes G H u = 4) :
    ∃ x ∈ bareRow G u ∩ H, bareDegree G x = 9 ∧ spokes G H x = 7 := by
  let S := bareRow G u ∩ H
  have hS7 : S.card = 7 := by
    have hc := (bare_row_cut (G := G) (H := H) u).1
    change S.card + spokes G H u = bareDegree G u at hc
    omega
  have hBudget := rank_twelve_eleven_four_local_row_budget c hH hAlpha hSpokes huH hu11 hu4
  change (∑ x ∈ S, (7 - spokes G H x)) ≤ 3 ∧ 63 ≤ (∑ x ∈ S, bareDegree G x) ∧ _ at hBudget
  by_contra hn
  have hEach : ∀ x ∈ S, bareDegree G x ≤ 8 + 2 * (7 - spokes G H x) := by
    intro x hx
    have hxH := (mem_inter.mp hx).2
    have hux := (mem_filter.mp (mem_inter.mp hx).1).2
    have hb := rank_twelve_eleven_four_neighbor_grade_le_ten c hH hAlpha hSpokes huH hu11 hu4 hxH hux
    have hs := hSpokes x hxH
    by_cases hx7 : spokes G H x = 7
    · have hc := rank_twelve_no_eight_grade_deficit_bound c hH hAlpha hSpokes hxH
      have hn9 : bareDegree G x ≠ 9 := fun he => hn ⟨ x, hx, he, hx7 ⟩
      omega
    · omega
  have hh := sum_le_sum hEach
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, hS7] at hh
  omega

#print axioms rank_twelve_eleven_four_has_old_nine_seven
end Erdos151.Order67
