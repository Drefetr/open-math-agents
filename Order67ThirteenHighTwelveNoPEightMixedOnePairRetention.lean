import Order67ThirteenHighTwelveNoPEightMixedOnePairSingleGrade

/-! Double terminals retain every other center's leaves, and single terminals retain both doubles' leaves. -/
namespace Erdos151.Order67.EightMixedProbe

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p : Fin 67}

open Classical in
theorem one_pair_single_six_omissions (K : EightMixedProbe G H u p) (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (h8 : (H.filter fun x => spokes G H x = 8).card = 8)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8) (hup : Bare G u p)
    (hM2 : (noPEightPairMembers G H).card = 2) (hp1 : (noPMixedLeaves G H p).card = 1)
    (hSix : (K.anchors ∩ H.filter (fun x => spokes G H x = 8)).card = 6) :
    let U := H.filter fun x => spokes G H x = 8
    U \ K.anchors = noPMixedLeaves G H p ∪ (noPEightPairMembers G H \ K.anchors) := by
  intro U
  let J := K.anchors
  let M := noPEightPairMembers G H
  let L := noPMixedLeaves G H p
  have hD := (no_p_mixed_leaf_set_disjoint_pairs ctx hH hAlpha hP hpH hp8).mono_right (sdiff_subset : M \ J ⊆ M)
  have hL : L ⊆ U \ J := by
    intro x hx
    obtain ⟨hxU,hpx⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨hxU,fun h => K.indep K.center_selected h hpx.1.ne hpx.1⟩
  have hM : M \ J ⊆ U \ J := sdiff_subset_sdiff_left J (filter_subset _ _)
  have hCount := K.pair_member_count ctx hH hAlpha hP h8 huH hu8 hpH hp8 hup
  change M.card = 2 * (J ∩ M).card at hCount
  have hMC := card_sdiff_add_card_inter M J
  rw [inter_comm] at hMC
  have hMCard : M.card = 2 := hM2
  have hOM : (M \ J).card = 1 := by omega
  have hUC := card_sdiff_add_card_inter U J
  rw [inter_comm,show (J ∩ U).card = 6 from hSix,show U.card = 8 from h8] at hUC
  symm
  apply eq_of_subset_of_card_le (union_subset hL hM)
  rw [card_union_of_disjoint hD,show L.card = 1 from hp1,hOM]
  omega

#print axioms one_pair_single_six_omissions

open Classical in
theorem one_pair_single_keeps_doubles (K : EightMixedProbe G H u p) (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (h8 : (H.filter fun x => spokes G H x = 8).card = 8)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8) (hup : Bare G u p)
    (hM2 : (noPEightPairMembers G H).card = 2) (hp1 : (noPMixedLeaves G H p).card = 1) :
    let X := H \ H.filter fun x => spokes G H x = 8
    ∀ q ∈ X, (noPMixedLeaves G H q).card = 2 → noPMixedLeaves G H q ⊆ K.anchors := by
  intro X q hq hq2 x hx
  let U := H.filter fun x => spokes G H x = 8
  let L := noPMixedLeaves G H
  let M := noPEightPairMembers G H
  let J := K.anchors
  obtain ⟨hqH,hqU⟩ := mem_sdiff.mp hq
  have hq8 : spokes G H q ≠ 8 := fun h => hqU (mem_filter.mpr ⟨hqH,h⟩)
  have hqp : q ≠ p := fun h => by rw [h,hp1] at hq2; omega
  have hNoP : x ∉ L p := fun h => Finset.disjoint_left.mp
    (no_p_mixed_leaves_disjoint ctx hH hAlpha hP hqH hpH hqp) hx h
  have hNoM : x ∉ M := fun h => Finset.disjoint_left.mp
    (no_p_mixed_leaf_set_disjoint_pairs ctx hH hAlpha hP hqH hq8) hx h
  by_contra hxJ
  have hxO : x ∈ U \ J := mem_sdiff.mpr ⟨(mem_filter.mp hx).1,hxJ⟩
  rcases K.mark_count with hFive | hSix
  · obtain ⟨t,ht,hT⟩ := K.five_exterior_pair hH h8 huH hu8 hpH hp8 hFive
    obtain ⟨hO,hCount⟩ := K.five_companion_leaf_count ctx hH hAlpha hP h8 huH hu8 hpH hp8 hup hFive ht hT
    change (L p).card + (L t).card + M.card / 2 = 3 at hCount
    have hpL : (L p).card = 1 := hp1
    have hqL : (L q).card = 2 := hq2
    have hM : M.card = 2 := hM2
    have hqt : q ≠ t := fun h => by rw [h] at hqL; omega
    have hNoT : x ∉ L t := fun h => Finset.disjoint_left.mp
      (no_p_mixed_leaves_disjoint ctx hH hAlpha hP hqH (mem_sdiff.mp (mem_of_mem_erase ht)).1 hqt) hx h
    have h := mem_union.mp (hO ▸ hxO)
    exact h.elim (fun h => (mem_union.mp h).elim hNoP hNoT) (fun h => hNoM (mem_sdiff.mp h).1)
  · have hO := K.one_pair_single_six_omissions ctx hH hAlpha hP h8 huH hu8 hpH hp8 hup hM2 hp1 hSix
    have h := mem_union.mp (hO ▸ hxO)
    exact h.elim hNoP (fun h => hNoM (mem_sdiff.mp h).1)

#print axioms one_pair_single_keeps_doubles
end Erdos151.Order67.EightMixedProbe
