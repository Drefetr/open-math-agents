import Order67ThirteenHighTwelveNoPEightMixedPairCut

/-! The omitted marks include the chosen center's leaves and one end of each pair. -/
namespace Erdos151.Order67.EightMixedProbe

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem omitted_leaf_pair_capacity
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p : Fin 67}
    (K : EightMixedProbe G H u p) (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (h8 : (H.filter fun x => spokes G H x = 8).card = 8)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8) (hup : Bare G u p) :
    let U := H.filter fun x => spokes G H x = 8
    (noPMixedLeaves G H p).card + (noPEightPairMembers G H).card / 2 + (K.anchors ∩ U).card ≤ 8 := by
  intro U
  let J := K.anchors
  let L := noPMixedLeaves G H p
  let M := noPEightPairMembers G H
  have hL : L ⊆ U \ J := by
    intro x hx
    obtain ⟨hxU,hpx⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨hxU,fun h => K.indep K.center_selected h hpx.1.ne hpx.1⟩
  have hM : M \ J ⊆ U \ J := sdiff_subset_sdiff_left J (filter_subset _ _)
  have hD : Disjoint L (M \ J) :=
    (no_p_mixed_leaf_set_disjoint_pairs ctx hH hAlpha hP hpH hp8).mono_right sdiff_subset
  have hC := card_le_card (union_subset hL hM)
  rw [card_union_of_disjoint hD] at hC
  have hEven : M.card = 2 * (J ∩ M).card := K.pair_member_count ctx hH hAlpha hP h8 huH hu8 hpH hp8 hup
  have hSplit := card_sdiff_add_card_inter M J
  rw [inter_comm] at hSplit
  have hU := card_sdiff_add_card_inter U J
  rw [inter_comm,show U.card = 8 from h8] at hU
  change L.card + M.card / 2 + (J ∩ U).card ≤ 8
  omega

#print axioms omitted_leaf_pair_capacity
end Erdos151.Order67.EightMixedProbe
