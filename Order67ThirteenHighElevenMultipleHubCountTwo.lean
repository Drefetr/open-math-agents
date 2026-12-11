import Order67ThirteenHighElevenMultipleHubThreeImpossible
/-! There are at most two degree-eleven highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open Classical in
theorem rank_eleven_grade_eleven_count_le_two
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) :
    (H.filter (fun x => bareDegree G x = 11)).card ≤ 2 := by
  have hh := rank_eleven_grade_eleven_count_le_three c hH hAlpha hpH hp11
  by_contra hn
  have he : (H.filter (fun x => bareDegree G x = 11)).card = 3 := by omega
  exact rank_eleven_three_grade_eleven_impossible c hH hAlpha he hpH hp11
#print axioms rank_eleven_grade_eleven_count_le_two
end Erdos151.Order67
