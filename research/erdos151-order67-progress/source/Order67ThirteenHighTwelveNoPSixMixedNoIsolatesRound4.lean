import Order67ThirteenHighTwelveNoPSixOneIsolateMixedImpossibleRound4
import Order67ThirteenHighTwelveNoPSixTwoIsolatesMixedImpossibleRound4
import Order67ThirteenHighTwelveNoPSixBareMixedIsolatesAtMostTwoRound4

/-! A bare mixed edge forces every mark to have a high bare neighbor. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open Classical in
theorem rank_twelve_no_p_six_mixed_no_isolates_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h6 : (H.filter fun y => spokes G H y = 8).card = 6)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hvH : v ∈ H) (hvNot8 : spokes G H v ≠ 8)
    (huv : Bare G u v) :
    (H.filter (fun z => spokes G H z = 8 ∧ bareContacts G H z = 0)).card = 0 := by
  have hCap := rank_twelve_no_p_six_bare_mixed_isolates_at_most_two_round4 ctx hH hAlpha hP h6 huH hu8 hvH huv
  by_contra hn
  rcases (show (H.filter (fun z => spokes G H z = 8 ∧ bareContacts G H z = 0)).card = 1 ∨
      (H.filter (fun z => spokes G H z = 8 ∧ bareContacts G H z = 0)).card = 2 by omega) with h1 | h2
  · exact rank_twelve_no_p_six_one_isolate_mixed_impossible_round4 ctx hH hAlpha hP h6 h1 huH hu8 hvH hvNot8 huv
  · exact rank_twelve_no_p_six_two_isolates_mixed_impossible_round4 ctx hH hAlpha hP h6 h2 huH hu8 hvH hvNot8 huv

#print axioms rank_twelve_no_p_six_mixed_no_isolates_round4
end Erdos151.Order67
