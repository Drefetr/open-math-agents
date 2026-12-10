import Order67PEmptyFourIsolatedComplete
import Order67PEmptyFourMixedFour
import Order67PEmptyFourMixedThree

/-! Empty P is impossible with exactly four eight-spoke highs. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_four_eight_spoke_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4) : False := by
  by_cases hNoMixed : ∀ u ∈ H, spokes G H u = 8 →
      ∀ v ∈ H, spokes G H v ≠ 8 → ¬ Bare G u v
  · exact noP_four_no_mixed_impossible hG hNo14 hH hLow hSpokes hAlpha hP hCount hNoMixed
  · push_neg at hNoMixed
    obtain ⟨u,hu,hu8,v,hv,_,huv⟩ := hNoMixed
    obtain ⟨h3,h4,_,_⟩ := noP_four_mixed_leaf_count hG hNo14 hH hLow hSpokes hAlpha hP hCount
      hu hu8 hv huv
    have hn3 := noP_four_mixed_not_three hG hNo14 hH hLow hSpokes hAlpha hP hCount hu hu8 hv huv
    have hn4 := noP_four_mixed_not_four hG hNo14 hH hLow hSpokes hAlpha hP hCount hu hu8 hv huv
    omega

#print axioms noP_four_eight_spoke_impossible
end Erdos151.Order67.ThirteenHighThirteen
