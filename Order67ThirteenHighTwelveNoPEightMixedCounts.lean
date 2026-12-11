import Order67ThirteenHighTwelveNoPEightMixedLeafBounds
import Order67ThirteenHighTwelveNoPEightMixedTwoPairsImpossible

/-! In the no-isolate branch only zero or one pair can remain. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem rank_twelve_no_p_eight_probe_at_leaf (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (h8 : (H.filter fun x => spokes G H x = 8).card = 8) {u p : Fin 67}
    (hp : p ∈ H \ H.filter (fun x => spokes G H x = 8)) (hu : u ∈ noPMixedLeaves G H p) :
    Nonempty (EightMixedProbe G H u p) := by
  obtain ⟨hpH,hpU⟩ := mem_sdiff.mp hp
  obtain ⟨huU,hpu⟩ := mem_filter.mp hu
  obtain ⟨huH,hu8⟩ := mem_filter.mp huU
  exact EightMixedProbe.exists_probe ctx hH hAlpha hP h8 huH hu8 hpH
    (fun h => hpU (mem_filter.mpr ⟨hpH,h⟩)) hpu.1.symm

open Classical in
theorem rank_twelve_no_p_eight_pair_count_of_no_isolate (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (h8 : (H.filter fun x => spokes G H x = 8).card = 8) (hI0 : (noPEightIsolates G H).card = 0) :
    (noPEightPairMembers G H).card = 0 ∨ (noPEightPairMembers G H).card = 2 := by
  obtain ⟨u,huH,hu8,p,hpH,hp8,hup⟩ := rank_twelve_no_p_eight_has_bare_mixed_edge ctx hH hAlpha hP h8
  obtain ⟨K⟩ := EightMixedProbe.exists_probe ctx hH hAlpha hP h8 huH hu8 hpH hp8 hup.1
  let U := H.filter fun x => spokes G H x = 8
  let X := H \ U
  let L := noPMixedLeaves G H
  let M := noPEightPairMembers G H
  have hPos : 0 < (L p).card := card_pos.mpr
    ⟨u,mem_filter.mpr ⟨mem_filter.mpr ⟨huH,hu8⟩,flipBare hup⟩⟩
  have hEven : M.card = 2 * (K.anchors ∩ M).card := K.pair_member_count ctx hH hAlpha hP h8 huH hu8 hpH hp8 hup
  have hCap := K.omitted_leaf_pair_capacity ctx hH hAlpha hP h8 huH hu8 hpH hp8 hup
  change (L p).card + M.card / 2 + (K.anchors ∩ U).card ≤ 8 at hCap
  have hM4 : M.card ≠ 4 := fun h => rank_twelve_no_p_eight_two_pairs_impossible ctx hH hAlpha hP h8 hI0 h
  have hM6 : M.card ≠ 6 := by
    intro h
    rcases K.mark_count with hFive | hSix
    · obtain ⟨q,hq,hT⟩ := K.five_exterior_pair hH h8 huH hu8 hpH hp8 hFive
      have hCount := (K.five_companion_leaf_count ctx hH hAlpha hP h8 huH hu8 hpH hp8 hup hFive hq hT).2
      change (L p).card + (L q).card + M.card / 2 = 3 at hCount
      omega
    · change (K.anchors ∩ U).card = 6 at hSix
      omega
  change M.card = 0 ∨ M.card = 2
  have hK : (K.anchors ∩ U).card = 5 ∨ (K.anchors ∩ U).card = 6 := K.mark_count
  omega

#print axioms rank_twelve_no_p_eight_probe_at_leaf
#print axioms rank_twelve_no_p_eight_pair_count_of_no_isolate

open Classical in
theorem rank_twelve_no_p_eight_center_bound (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (h8 : (H.filter fun x => spokes G H x = 8).card = 8) {p : Fin 67}
    (hp : p ∈ H \ H.filter (fun x => spokes G H x = 8)) : (noPMixedLeaves G H p).card ≤ 2 := by
  by_cases h : 0 < (noPMixedLeaves G H p).card
  · obtain ⟨u,hu⟩ := card_pos.mp h
    obtain ⟨K⟩ := rank_twelve_no_p_eight_probe_at_leaf ctx hH hAlpha hP h8 hp hu
    obtain ⟨huH,hu8⟩ := mem_filter.mp (mem_filter.mp hu).1
    obtain ⟨hpH,hpU⟩ := mem_sdiff.mp hp
    exact K.leaf_count_le_two ctx hH hAlpha hP h8 huH hu8 hpH (fun e => hpU (mem_filter.mpr ⟨hpH,e⟩))
      (flipBare (mem_filter.mp hu).2)
  · omega

#print axioms rank_twelve_no_p_eight_center_bound
end Erdos151.Order67
