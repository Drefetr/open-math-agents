import Order67ThirteenHighTwelveNoPEightMixedIsolateNoneRound4
import Order67ThirteenHighTwelveNoPEightMixedOnePairImpossible

/-! All eight-spoke highs are leaves of exterior centers in the surviving count-eight case. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem rank_twelve_no_p_eight_no_pairs {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h8 : (H.filter fun x => spokes G H x = 8).card = 8) :
    (noPEightPairMembers G H).card = 0 := by
  have hI0 := rank_twelve_no_p_eight_no_isolates_round4 ctx hH hAlpha hP h8
  rcases rank_twelve_no_p_eight_pair_count_of_no_isolate ctx hH hAlpha hP h8 hI0 with h | h
  · exact h
  · exact (rank_twelve_no_p_eight_one_pair_impossible ctx hH hAlpha hP h8 hI0 h).elim

#print axioms rank_twelve_no_p_eight_no_pairs
end Erdos151.Order67
