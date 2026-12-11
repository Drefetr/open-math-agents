import Order67ThirteenHighElevenMultipleHubCount
/-! Three hubs each have one to three low spokes. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open Classical in
theorem rank_eleven_three_grade_eleven_spokes_range
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hM3 : (H.filter (fun x => bareDegree G x = 11)).card = 3)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) :
    1 ≤ spokes G H p ∧ spokes G H p ≤ 3 := by
  have hb := rank_eleven_grade_eleven_multiplicity_budget c hH hAlpha hpH hp11
  dsimp only at hb
  rw [hM3] at hb
  have hm := rank_eleven_grade_eleven_count_le_spokes_add_two c hH hAlpha hpH hp11
  rw [hM3] at hm
  have hc := rank_eleven_zero_eights_grade_eleven_spokes_le_four c hH hAlpha
    (rank_eleven_no_eight_spokes c hH hAlpha) hpH hp11
  constructor
  · omega
  · by_contra hn
    have he : spokes G H p = 4 := by omega
    rw [he] at hb
    norm_num at hb
#print axioms rank_eleven_three_grade_eleven_spokes_range
end Erdos151.Order67
