import Order67PEmptySixSixSingles
import Order67PEmptySixThreeDoublesFinish
import Order67PEmptySixTwoDoublesFinish
import Order67PEmptySixOneDoubleFinish

/-! Six eight-spoke highs are impossible when P is empty. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_six_eight_spoke_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6) :
    False := by
  obtain ⟨_,_,_,hs | hs | hs | hs⟩ := noP_six_mixed_leaf_profiles hG hNo14 hH hLow hSpokes hAlpha hP hCount
  · exact noP_six_no_six_single_leaf_centers hG hNo14 hH hLow hSpokes hAlpha hP hCount hs.1
  · exact noP_six_one_double_centers_impossible hG hNo14 hH hLow hSpokes hAlpha hP hCount hs.1 hs.2
  · exact noP_six_two_double_centers_impossible hG hNo14 hH hLow hSpokes hAlpha hP hCount hs.1 hs.2
  · exact noP_six_three_double_centers_impossible hG hNo14 hH hLow hSpokes hAlpha hP hCount hs.1 hs.2

#print axioms noP_six_eight_spoke_impossible
end Erdos151.Order67.ThirteenHighThirteen