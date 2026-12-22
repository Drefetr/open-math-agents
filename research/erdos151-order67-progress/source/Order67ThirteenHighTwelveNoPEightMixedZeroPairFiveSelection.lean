import Order67ThirteenHighTwelveNoPEightMixedZeroPairBareProfiles

/-! A five-mark probe with no pairs discards exactly the two selected centers' leaves. -/
namespace Erdos151.Order67.EightMixedProbe

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)

open Classical in
theorem zero_pair_five_selection {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p : Fin 67}
    (K : EightMixedProbe G H u p) (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (h8 : (H.filter fun x => spokes G H x = 8).card = 8) (hM0 : (noPEightPairMembers G H).card = 0)
    (hu : u ∈ noPMixedLeaves G H p)
    (hFive : (K.anchors ∩ H.filter (fun x => spokes G H x = 8)).card = 5) :
    let X := H \ H.filter fun x => spokes G H x = 8
    let L := noPMixedLeaves G H
    p ∈ X → ∃ q ∈ X.erase p, K.anchors ∩ X = {p,q} ∧ (L p).card + (L q).card = 3 ∧
      ∀ t ∈ X, t ≠ p → t ≠ q → L t ⊆ K.anchors := by
  intro X L hp
  let U := H.filter fun x => spokes G H x = 8
  let M := noPEightPairMembers G H
  obtain ⟨hpH,hpU⟩ := mem_sdiff.mp hp
  obtain ⟨huH,hu8⟩ := mem_filter.mp (mem_filter.mp hu).1
  have hp8 : spokes G H p ≠ 8 := fun h => hpU (mem_filter.mpr ⟨hpH,h⟩)
  have hup : Bare G u p := flipBare (mem_filter.mp hu).2
  obtain ⟨q,hq,hT⟩ := K.five_exterior_pair hH h8 huH hu8 hpH hp8 hFive
  obtain ⟨hO,hCount⟩ := K.five_companion_leaf_count ctx hH hAlpha hP h8 huH hu8 hpH hp8 hup hFive hq hT
  change U \ K.anchors = (L p ∪ L q) ∪ (M \ K.anchors) at hO
  have hME : M = ∅ := card_eq_zero.mp hM0
  rw [hME,empty_sdiff,union_empty] at hO
  change (L p).card + (L q).card + (noPEightPairMembers G H).card / 2 = 3 at hCount
  refine ⟨q,hq,hT,by omega,?_⟩
  intro t ht htp htq x hx
  by_contra h
  have hxO : x ∈ U \ K.anchors := mem_sdiff.mpr ⟨(mem_filter.mp hx).1,h⟩
  have htH := (mem_sdiff.mp ht).1
  have hqH := (mem_sdiff.mp (mem_of_mem_erase hq)).1
  exact (mem_union.mp (hO ▸ hxO)).elim
    (fun h => Finset.disjoint_left.mp (no_p_mixed_leaves_disjoint ctx hH hAlpha hP htH hpH htp) hx h)
    (fun h => Finset.disjoint_left.mp (no_p_mixed_leaves_disjoint ctx hH hAlpha hP htH hqH htq) hx h)

#print axioms zero_pair_five_selection
end Erdos151.Order67.EightMixedProbe
