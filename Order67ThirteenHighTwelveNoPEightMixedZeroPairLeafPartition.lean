import Order67ThirteenHighTwelveNoPEightMixedZeroPairCenters

/-! When pairs and isolates are absent, every marked high is a leaf. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)

open Classical in
theorem rank_twelve_no_p_eight_zero_pair_leaf_partition {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (hI0 : (noPEightIsolates G H).card = 0)
    (hM0 : (noPEightPairMembers G H).card = 0) :
    let U := H.filter fun x => spokes G H x = 8
    let X := H \ U
    ∀ x ∈ U, ∃ p ∈ X, x ∈ noPMixedLeaves G H p ∧ H.filter (Bare G x) = {p} := by
  intro U X x hx
  obtain ⟨hxH,hx8⟩ := mem_filter.mp hx
  obtain ⟨_,_,p,hpH,hRow,hxp⟩ := rank_twelve_no_p_eight_regular_of_no_isolate ctx hH hAlpha hP hI0 hxH hx8
  have hpU : p ∉ U := by
    intro h
    have hxP : x ∈ noPEightPairMembers G H := mem_filter.mpr ⟨hx,card_pos.mpr ⟨p,mem_filter.mpr ⟨h,hxp⟩⟩⟩
    have hPos : 0 < (noPEightPairMembers G H).card := card_pos.mpr ⟨x,hxP⟩
    omega
  exact ⟨p,mem_sdiff.mpr ⟨hpH,hpU⟩,mem_filter.mpr ⟨hx,flipBare hxp⟩,hRow⟩

#print axioms rank_twelve_no_p_eight_zero_pair_leaf_partition
end Erdos151.Order67
