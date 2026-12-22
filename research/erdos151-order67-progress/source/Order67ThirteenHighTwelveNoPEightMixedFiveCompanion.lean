import Order67ThirteenHighTwelveNoPEightMixedLeafCut

/-! A five-mark terminal has one companion center. -/
namespace Erdos151.Order67.EightMixedProbe

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)

open Classical in
theorem five_exterior_pair
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p : Fin 67}
    (K : EightMixedProbe G H u p) (hH : H.card = 13)
    (h8 : (H.filter fun x => spokes G H x = 8).card = 8)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8)
    (hFive : (K.anchors ∩ H.filter (fun x => spokes G H x = 8)).card = 5) :
    let X := H \ H.filter fun x => spokes G H x = 8
    ∃ q ∈ X.erase p, K.anchors ∩ X = {p,q} := by
  intro X
  let U := H.filter fun x => spokes G H x = 8
  let T := K.anchors ∩ X
  have hP2 := (K.exterior_crossing_lower hH h8 huH hu8).1
  change T.card + (K.anchors ∩ U).card = 7 at hP2
  rw [show (K.anchors ∩ U).card = 5 from hFive] at hP2
  have hT2 : T.card = 2 := by omega
  have hpX : p ∈ X := mem_sdiff.mpr ⟨hpH,fun h => hp8 (mem_filter.mp h).2⟩
  have hpT : p ∈ T := mem_inter.mpr ⟨K.center_selected,hpX⟩
  obtain ⟨q,hq,hqp⟩ := exists_mem_ne (by rw [hT2]; decide : 1 < T.card) p
  have hT : T = {p,q} := (eq_of_subset_of_card_le (insert_subset hpT (singleton_subset_iff.mpr hq)) (by
    rw [card_insert_of_notMem (fun h => hqp (mem_singleton.mp h).symm),card_singleton,hT2])).symm
  exact ⟨q,mem_erase.mpr ⟨hqp,(mem_inter.mp hq).2⟩,hT⟩

#print axioms five_exterior_pair

open Classical in
theorem five_companion_leaf_count
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p q : Fin 67}
    (K : EightMixedProbe G H u p) (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (h8 : (H.filter fun x => spokes G H x = 8).card = 8)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8) (hup : Bare G u p)
    (hFive : (K.anchors ∩ H.filter (fun x => spokes G H x = 8)).card = 5) :
    let U := H.filter fun x => spokes G H x = 8
    let X := H \ U
    let L := noPMixedLeaves G H
    let M := noPEightPairMembers G H
    q ∈ X.erase p → K.anchors ∩ X = {p,q} →
      U \ K.anchors = (L p ∪ L q) ∪ (M \ K.anchors) ∧ (L p).card + (L q).card + M.card / 2 = 3 := by
  intro U X L M hq hT
  let J := K.anchors
  let O := U \ J
  obtain ⟨hqp,hqX⟩ := mem_erase.mp hq
  obtain ⟨hqH,hqU⟩ := mem_sdiff.mp hqX
  have hq8 : spokes G H q ≠ 8 := fun h => hqU (mem_filter.mpr ⟨hqH,h⟩)
  have hqJ : q ∈ J := (mem_inter.mp (hT.symm ▸ mem_insert_of_mem (mem_singleton_self q))).1
  have hOwn (a : Fin 67) (ha : a ∈ J) : L a ⊆ O := by
    intro x hx
    obtain ⟨hxU,hax⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨hxU,fun h => K.indep ha h hax.1.ne hax.1⟩
  have hMP : M \ J ⊆ O := sdiff_subset_sdiff_left J (filter_subset _ _)
  have hCols := (K.five_spokes_and_columns hFive).2
  have hO : O = (L p ∪ L q) ∪ (M \ J) := by
    apply Subset.antisymm _ (union_subset (union_subset (hOwn p K.center_selected) (hOwn q hqJ)) hMP)
    intro x hx
    obtain ⟨hxU,hxJ⟩ := mem_sdiff.mp hx
    by_contra hn
    have hxP : x ∉ L p := fun h => hn (mem_union_left _ (mem_union_left _ h))
    have hxQ : x ∉ L q := fun h => hn (mem_union_left _ (mem_union_right _ h))
    have hxM : x ∉ M := fun h => hn (mem_union_right _ (mem_sdiff.mpr ⟨h,hxJ⟩))
    have hxu : x ≠ u := fun h => hxP (h.symm ▸ (show u ∈ L p from
      mem_filter.mpr ⟨mem_filter.mpr ⟨huH,hu8⟩,flipBare hup⟩))
    have hPos := hCols x (mem_erase.mpr ⟨hxu,mem_sdiff.mpr ⟨(mem_filter.mp hxU).1,hxJ⟩⟩)
    change (if x ∈ U then 1 else 2) ≤ bareContacts G (J ∩ H) x at hPos
    rw [if_pos hxU] at hPos
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < ((J ∩ H).filter (Bare G x)).card from hPos)
    obtain ⟨hyS,hxy⟩ := mem_filter.mp hy
    obtain ⟨hyJ,hyH⟩ := mem_inter.mp hyS
    have hyU : y ∉ U := fun h => hxM (mem_filter.mpr ⟨hxU,card_pos.mpr ⟨y,mem_filter.mpr ⟨h,hxy⟩⟩⟩)
    have hyT : y ∈ K.anchors ∩ X := mem_inter.mpr ⟨hyJ,mem_sdiff.mpr ⟨hyH,hyU⟩⟩
    have h := hT ▸ hyT
    rw [mem_insert,mem_singleton] at h
    rcases h with rfl | rfl
    · exact hxP (mem_filter.mpr ⟨hxU,flipBare hxy⟩)
    · exact hxQ (mem_filter.mpr ⟨hxU,flipBare hxy⟩)
  have hDPQ := no_p_mixed_leaves_disjoint ctx hH hAlpha hP hpH hqH hqp.symm
  have hDP := no_p_mixed_leaf_set_disjoint_pairs ctx hH hAlpha hP hpH hp8
  have hDQ := no_p_mixed_leaf_set_disjoint_pairs ctx hH hAlpha hP hqH hq8
  have hDisj : Disjoint (L p ∪ L q) (M \ J) := (disjoint_union_left.mpr ⟨hDP,hDQ⟩).mono_right sdiff_subset
  have hO3 : O.card = 3 := by
    have hh := card_sdiff_add_card_inter U J
    rw [inter_comm] at hh
    change O.card + (J ∩ U).card = U.card at hh
    rw [show (J ∩ U).card = 5 from hFive,show U.card = 8 from h8] at hh
    omega
  have hEven := K.pair_member_count ctx hH hAlpha hP h8 huH hu8 hpH hp8 hup
  change M.card = 2 * (J ∩ M).card at hEven
  have hMSplit := card_sdiff_add_card_inter M J
  rw [inter_comm] at hMSplit
  rw [hO,card_union_of_disjoint hDisj,card_union_of_disjoint hDPQ] at hO3
  change (L p).card + (L q).card + (M \ J).card = 3 at hO3
  exact ⟨hO,by omega⟩

#print axioms five_companion_leaf_count
end Erdos151.Order67.EightMixedProbe
