import Order67ThirteenHighTwelveNoPEightMixedZeroPairSinglesEdge

/-! A probe at a double retains the leaves of the other double centers. -/
namespace Erdos151.Order67.EightMixedProbe

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem zero_pair_double_keeps_other_doubles {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p : Fin 67}
    (K : EightMixedProbe G H u p) (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (h8 : (H.filter fun x => spokes G H x = 8).card = 8) (hM0 : (noPEightPairMembers G H).card = 0)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8) (hup : Bare G u p)
    (hp2 : (noPMixedLeaves G H p).card = 2) :
    let X := H \ H.filter fun x => spokes G H x = 8
    let L := noPMixedLeaves G H
    ∀ q ∈ X, q ≠ p → (L q).card = 2 → L q ⊆ K.anchors := by
  intro X L q hq hqp hq2 x hx
  let U := H.filter fun y => spokes G H y = 8
  let M := noPEightPairMembers G H
  let J := K.anchors
  have hqH := (mem_sdiff.mp hq).1
  rcases K.mark_count with hFive | hSix
  · obtain ⟨t,ht,hT⟩ := K.five_exterior_pair hH h8 huH hu8 hpH hp8 hFive
    obtain ⟨hO,hCount⟩ := K.five_companion_leaf_count ctx hH hAlpha hP h8 huH hu8 hpH hp8 hup hFive ht hT
    change (L p).card + (L t).card + M.card / 2 = 3 at hCount
    have hpL : (L p).card = 2 := hp2
    have hM : M.card = 0 := hM0
    have hqt : q ≠ t := fun h => by rw [h] at hq2; omega
    have hNoA : x ∉ L p := fun h => Finset.disjoint_left.mp
      (no_p_mixed_leaves_disjoint ctx hH hAlpha hP hqH hpH hqp) hx h
    have hNoT : x ∉ L t := fun h => Finset.disjoint_left.mp
      (no_p_mixed_leaves_disjoint ctx hH hAlpha hP hqH (mem_sdiff.mp (mem_of_mem_erase ht)).1 hqt) hx h
    by_contra h
    have hxO : x ∈ U \ J := mem_sdiff.mpr ⟨(mem_filter.mp hx).1,h⟩
    rcases mem_union.mp (hO ▸ hxO) with he | he
    · exact (mem_union.mp he).elim hNoA hNoT
    · have hPos := card_pos.mpr ⟨x,(mem_sdiff.mp he).1⟩
      exact (Nat.ne_of_gt hPos) hM0
  · exact K.six_double_keeps_other_leaves ctx hH hAlpha hP h8 hSix hp2 hpH hqH hqp.symm hx

#print axioms zero_pair_double_keeps_other_doubles
end Erdos151.Order67.EightMixedProbe
