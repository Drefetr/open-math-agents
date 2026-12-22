import Order67PEmptySixIsolatedHolderSlots
import Order67ThirteenHighTwelveNoPSixNoMixedIsolationHolderGeometry
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open AtMostFiveHigh (fiber fiber_contact fiber_card_le_two low_holder_seen ordinaryContacts
  oneContact sum_fiber_sizes induced_local_of_no_enlargement four_clique_absurd)
open ElevenHighThirteen (lows spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem rank_twelve_no_p_six_isolated_holder_configuration
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    (hIso : ∀ x ∈ H, spokes G H x = 8 → ∀ y ∈ H, ¬ G.Adj x y)
    (hGrade : ∀ x, bareDegree G x ≤ 9)
    (hu : u ∈ H) (hu8 : spokes G H u = 8) :
    let C := (lows H).filter (Bare G u)
    let F := fiber G C H
    (C.filter (fun a => (F a).card = 3)).card = 4 ∧
    (∀ x ∈ H.erase u, ordinaryContacts G C x = 1) ∧
    (∀ a ∈ C, (F a).card = 0 ∨ (F a).card = 3) ∧
    (∀ a ∈ C, (F a).card = 3 →
      ∃ p ∈ F a, PureAt G p ∧ G.IsClique ((F a).erase p : Set (Fin 67))) :=
  eight_spoke_holder_configuration ctx.fourFree ctx.no14 hH hu hu8
    (rank_twelve_no_p_six_isolated_holder_geometry ctx hH hAlpha hP hCount hIso hGrade hu hu8)

#print axioms rank_twelve_no_p_six_isolated_holder_configuration
end Erdos151.Order67.ThirteenHighThirteen
