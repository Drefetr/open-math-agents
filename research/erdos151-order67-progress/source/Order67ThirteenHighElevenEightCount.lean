import Order67ThirteenHighElevenFiveComplete
import Order67ThirteenHighElevenFourComplete
import Order67ThirteenHighElevenThreeComplete

/-! At most two eight-spoke highs remain at independence eleven. -/
namespace Erdos151.Order67
open Finset SimpleGraph

open Classical in
theorem rank_eleven_eight_spoke_highs_card_le_two
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11) :
    (isolates G H).card ≤ 2 := by
  have h4 := rank_eleven_eight_spoke_highs_card_le_four c hH hAlpha
  by_contra! h
  rcases (show (isolates G H).card = 3 ∨ (isolates G H).card = 4 by omega) with h3 | h4'
  · exact rank_eleven_three_eights_impossible c hH hAlpha h3
  · exact rank_eleven_four_eights_impossible c hH hAlpha h4'

#print axioms rank_eleven_eight_spoke_highs_card_le_two
end Erdos151.Order67
