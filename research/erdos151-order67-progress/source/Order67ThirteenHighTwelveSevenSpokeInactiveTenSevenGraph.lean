import Order67ThirteenHighTwelveSevenSpokeTenSevenEndpointShape
import Order67ThirteenHighTwelveSevenSpokeInactiveTenSevenPair

/-! Original-graph assembly for the inactive (10,7) crossing. -/
namespace Erdos151.Order67.SevenSpokes

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

/-- Two actual adjacent inactive (10,7) roots cannot occur: construct their
ordinary local endpoints from the two bare rows, establish their exact
terminal profiles, and apply the common-mark crossing theorem. -/
theorem no_adjacent_inactive_ten_seven_roots
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) {x y : Fin 67}
    (hxH : x ∈ H) (hyH : y ∈ H)
    (hx10 : bareDegree G x = 10) (hy10 : bareDegree G y = 10)
    (hx7 : spokes G H x = 7) (hy7 : spokes G H y = 7)
    (hxy : Bare G x y) (hxInactive : InactiveMark G H x)
    (hyInactive : InactiveMark G H y) : False := by
  obtain ⟨e,he12,heWidth,_,_⟩ := exists_ten_seven_endpoint_profile
    ctx hH hAlpha hP hxH hx10 hx7
  obtain ⟨f,hf12,hfWidth,_,_⟩ := exists_ten_seven_endpoint_profile
    ctx hH hAlpha hP hyH hy10 hy7
  exact inactive_ten_seven_terminal_pair_impossible ctx hH hAlpha hP
    hxH hyH hx10 hy10 hx7 hy7 hxy hxInactive hyInactive e f he12 hf12 heWidth hfWidth

#print axioms no_adjacent_inactive_ten_seven_roots
end Erdos151.Order67.SevenSpokes
