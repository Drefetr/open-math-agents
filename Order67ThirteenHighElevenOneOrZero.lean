import Order67ThirteenHighElevenEightCount
import Order67ThirteenHighElevenTwoComplete

/-! The remaining independence-eleven cases have one or zero eight-spoke highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph

open Classical in
theorem rank_eleven_eight_spoke_highs_card_le_one
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11) :
    (isolates G H).card ≤ 1 := by
  have h2 := rank_eleven_eight_spoke_highs_card_le_two c hH hAlpha
  by_contra! h
  exact rank_eleven_two_eights_impossible c hH hAlpha (by omega)

#print axioms rank_eleven_eight_spoke_highs_card_le_one
end Erdos151.Order67
