import Order67ThirteenHighElevenMultipleHubFourFourImpossible
import Order67ThirteenHighElevenMultipleHubBothFour
/-! Two degree-eleven highs cannot coexist at rank eleven. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open Classical in
theorem rank_eleven_two_grade_eleven_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11)
    (hqH : q ∈ H) (hq11 : bareDegree G q = 11) (hpq : p ≠ q) : False := by
  obtain ⟨hM2,hp4,hq4⟩ := rank_eleven_two_grade_eleven_hubs_both_four c hH hAlpha hpH hp11 hqH hq11 hpq
  exact rank_eleven_two_hubs_four_four_impossible c hH hAlpha hM2 hpH hp11 hp4 hqH hq11 hq4 hpq
#print axioms rank_eleven_two_grade_eleven_impossible
end Erdos151.Order67
