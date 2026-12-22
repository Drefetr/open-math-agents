import Order67ThirteenHighTwelveNoPSixPositiveIsolatesCentersSingleRound4

/-! With two exceptional marks, a mixed edge eliminates all marked bare pairs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open Classical in
theorem rank_twelve_no_p_six_positive_isolates_no_mark_pairs_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h6 : (H.filter fun y => spokes G H y = 8).card = 6)
    (hPositive : 0 < (H.filter (fun z => spokes G H z = 8 ∧ bareContacts G H z = 0)).card)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hvH : v ∈ H) (hvNot8 : spokes G H v ≠ 8)
    (huv : Bare G u v) :
    ∀ z ∈ H.filter (fun y => spokes G H y = 8),
      ∀ w ∈ H.filter (fun y => spokes G H y = 8), ¬ Bare G z w := by
  obtain ⟨J,hJ,hLoc,hJ12,hChain,hvJ,hWidth,hR,hK,hD⟩ :=
    rank_twelve_no_p_six_bare_mixed_terminal_round4 ctx hH hAlpha hP h6 huH hu8 hvH huv
  have h5 := rank_twelve_no_p_six_positive_isolates_mixed_terminal_five_round4 ctx hH hAlpha hP h6 hPositive
    huH hu8 hvH huv hJ hLoc hJ12 hvJ hWidth hR hK hD
  exact (rank_twelve_no_p_six_mixed_five_no_mark_pairs_round4 ctx hH hAlpha hP h6 huH hu8 hvH hvNot8 huv hJ hvJ (by omega) h5).2

#print axioms rank_twelve_no_p_six_positive_isolates_no_mark_pairs_round4
end Erdos151.Order67
