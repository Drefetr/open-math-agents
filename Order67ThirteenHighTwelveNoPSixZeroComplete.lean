import Order67ThirteenHighTwelveNoPSixZeroSixSingles
import Order67ThirteenHighTwelveNoPSixZeroThreeDoublesFinish
import Order67ThirteenHighTwelveNoPSixZeroTwoDoublesFinish
import Order67ThirteenHighTwelveNoPSixZeroOneDoubleFinish
import Order67ThirteenHighTwelveNoPSixMixedNoIsolatesRound4

/-! Six eight-spoke highs are impossible when P is empty. -/

namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem rank_twelve_no_p_six_zero_eight_spoke_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    (hNoException : ∀ x ∈ H, spokes G H x = 8 → bareContacts G H x = 1) :
    False := by
  obtain ⟨_,_,_,hs | hs | hs | hs⟩ := rank_twelve_no_p_six_zero_exception_leaf_profiles ctx hH hAlpha hP hCount hNoException
  · exact rank_twelve_no_p_six_zero_no_six_single_leaf_centers ctx hH hAlpha hP hCount hNoException hs.1
  · exact rank_twelve_no_p_six_zero_one_double_centers_impossible ctx hH hAlpha hP hCount hNoException hs.1 hs.2
  · exact rank_twelve_no_p_six_zero_two_double_centers_impossible ctx hH hAlpha hP hCount hNoException hs.1 hs.2
  · exact rank_twelve_no_p_six_zero_three_double_centers_impossible ctx hH hAlpha hP hCount hNoException hs.1 hs.2

#print axioms rank_twelve_no_p_six_zero_eight_spoke_impossible

open Classical in
theorem rank_twelve_no_p_six_eight_spoke_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun v => spokes G H v = 8).card = 6) : False := by
  obtain ⟨v,hv,u,hu,hvu⟩ := rank_twelve_no_p_six_has_bare_mixed_edge ctx hH hAlpha hP hCount
  obtain ⟨huH,hu8⟩ := mem_filter.mp hu
  obtain ⟨hvH,hvOut⟩ := mem_sdiff.mp hv
  have hv8 : spokes G H v ≠ 8 := fun h => hvOut (mem_filter.mpr ⟨hvH,h⟩)
  have hZero := rank_twelve_no_p_six_mixed_no_isolates_round4 ctx hH hAlpha hP hCount
    huH hu8 hvH hv8 (RankTwelveCrossing.flipBare hvu)
  have hAll (x : Fin 67) (hx : x ∈ H) (hx8 : spokes G H x = 8) : bareContacts G H x = 1 := by
    have hCap := rank_twelve_no_p_eight_spoke_high_contact_cap ctx hH hAlpha hP hx hx8
    by_contra hn
    have hNone : bareContacts G H x = 0 := by omega
    have hPos : 0 < (H.filter (fun z => spokes G H z = 8 ∧ bareContacts G H z = 0)).card :=
      card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,hx8,hNone⟩⟩
    omega
  exact rank_twelve_no_p_six_zero_eight_spoke_impossible ctx hH hAlpha hP hCount hAll

#print axioms rank_twelve_no_p_six_eight_spoke_impossible
end Erdos151.Order67
