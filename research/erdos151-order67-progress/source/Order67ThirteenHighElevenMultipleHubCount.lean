import Order67ThirteenHighElevenMultipleHubBudget
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open Classical in
theorem rank_eleven_grade_eleven_count_le_three
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) :
    (H.filter (fun x => bareDegree G x = 11)).card ≤ 3 := by
  let M := H.filter (fun x => bareDegree G x = 11)
  have hb := rank_eleven_grade_eleven_multiplicity_budget c hH hAlpha hpH hp11
  change (M.card - 1) * (M.card + 3 - spokes G H p) + 5 * spokes G H p ≤ 23 at hb
  have hc := rank_eleven_zero_eights_grade_eleven_spokes_le_four c hH hAlpha
    (rank_eleven_no_eight_spokes c hH hAlpha) hpH hp11
  have hm := rank_eleven_grade_eleven_count_le_spokes_add_two c hH hAlpha hpH hp11
  change M.card ≤ spokes G H p + 2 at hm
  change M.card ≤ 3
  by_contra hn
  have hm4 : 4 ≤ M.card := by omega
  have hm6 : M.card ≤ 6 := by omega
  interval_cases hcp : spokes G H p <;> interval_cases hmp : M.card <;> simp_all <;> omega
#print axioms rank_eleven_grade_eleven_count_le_three
end Erdos151.Order67
