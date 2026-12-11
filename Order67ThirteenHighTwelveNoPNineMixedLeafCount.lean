import Order67ThirteenHighTwelveNoPNineMixedPairs

/-! A mixed probe loses its own leaves, one endpoint per pair, and at most one other eight-spoke vertex. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)

open Classical in
theorem no_p_mixed_leaf_set_disjoint_pairs
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8) : Disjoint (noPMixedLeaves G H p) (noPEightPairMembers G H) := by
  apply Finset.disjoint_left.mpr
  intro t htL htM
  obtain ⟨r,hr,htr⟩ := no_p_eight_pair_has_mate htM
  obtain ⟨htH,ht8⟩ := mem_filter.mp (mem_filter.mp htM).1
  obtain ⟨hrH,hr8⟩ := mem_filter.mp (mem_filter.mp hr).1
  have hpr := rank_twelve_no_eight_ten_eight_spoke_bare_mate_unique ctx hH hAlpha hP htH ht8 hpH hrH
    (flipBare (mem_filter.mp htL).2) htr.1
  exact hp8 (hpr.symm ▸ hr8)

open Classical in
theorem NineMixedProbe.other_omitted_eight_is_short
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p x : Fin 67} (K : NineMixedProbe G H u p)
    (hx : x ∈ H.filter fun t => spokes G H t = 8)
    (hxL : x ∉ noPMixedLeaves G H p) (hxM : x ∉ noPEightPairMembers G H) :
    0 < nineMixedShortage G H K.anchors x := by
  let U := H.filter fun t => spokes G H t = 8
  have hEmpty : (K.anchors ∩ H).filter (Bare G x) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro y hy hxy
    obtain ⟨hyJ,hyH⟩ := mem_inter.mp hy
    by_cases hyU : y ∈ U
    · exact hxM (mem_filter.mpr ⟨hx,card_pos.mpr ⟨y,mem_filter.mpr ⟨hyU,hxy⟩⟩⟩)
    · have hyX : y ∈ K.anchors ∩ (H \ H.filter (fun t => spokes G H t = 8)) :=
        mem_inter.mpr ⟨hyJ,mem_sdiff.mpr ⟨hyH,hyU⟩⟩
      have hyp := mem_singleton.mp (K.exterior ▸ hyX)
      exact hxL (mem_filter.mpr ⟨hx,flipBare (hyp ▸ hxy)⟩)
  unfold nineMixedShortage
  change 0 < (if spokes G H x = 8 then 1 else 2) - ((K.anchors ∩ H).filter (Bare G x)).card
  simp [(mem_filter.mp hx).2,hEmpty]

open Classical in
theorem NineMixedProbe.leaf_count
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p : Fin 67} (K : NineMixedProbe G H u p)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (h9 : (H.filter fun x => spokes G H x = 8).card = 9)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8) (hup : Bare G u p) :
    let U := H.filter fun t => spokes G H t = 8
    let M := noPEightPairMembers G H
    let L := noPMixedLeaves G H p
    let D := (U \ (L ∪ M)) \ K.anchors
    D.card ≤ 1 ∧ L.card + M.card / 2 + D.card = 3 ∧ (D.Nonempty → 7 ≤ spokes G H p) := by
  intro U M L D
  have huL : u ∈ L := mem_filter.mpr ⟨mem_filter.mpr ⟨huH,hu8⟩,flipBare hup⟩
  have hO (x : Fin 67) (hx : x ∈ D) : x ∈ (H \ K.anchors).erase u ∧ 0 < nineMixedShortage G H K.anchors x := by
    obtain ⟨hxS,hxJ⟩ := mem_sdiff.mp hx
    obtain ⟨hxU,hxRest⟩ := mem_sdiff.mp hxS
    have hxL : x ∉ L := fun h => hxRest (mem_union_left _ h)
    have hxM : x ∉ M := fun h => hxRest (mem_union_right _ h)
    exact ⟨mem_erase.mpr ⟨fun h => hxL (h.symm ▸ huL),mem_sdiff.mpr ⟨(mem_filter.mp hxU).1,hxJ⟩⟩,
      K.other_omitted_eight_is_short hxU hxL hxM⟩
  have hD1 : D.card ≤ 1 := by
    by_contra h
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < D.card)
    obtain ⟨y,hy,hyx⟩ := exists_mem_ne (by omega : 1 < D.card) x
    exact K.no_two_short_columns (hO x hx).1 (hO y hy).1 hyx (hO x hx).2 (hO y hy).2
  refine ⟨hD1,?_,fun ⟨x,hx⟩ => (K.shortage_consumes_budget (hO x hx).1 (hO x hx).2).1⟩
  have hLM : Disjoint L M := no_p_mixed_leaf_set_disjoint_pairs ctx hH hAlpha hP hpH hp8
  have hLU : L ⊆ U := filter_subset _ _
  have hMU : M ⊆ U := filter_subset _ _
  have hSize := card_sdiff_of_subset (union_subset hLU hMU)
  change (U \ (L ∪ M)).card = _ at hSize
  rw [card_union_of_disjoint hLM,show U.card = 9 from h9] at hSize
  have hPartition (x : Fin 67) (hx : x ∈ L) : x ∉ K.anchors := fun h =>
    K.indep K.exterior_selected h (mem_filter.mp hx).2.1.ne (mem_filter.mp hx).2.1
  have hSelected : K.anchors ∩ U = (K.anchors ∩ M) ∪ ((U \ (L ∪ M)) ∩ K.anchors) := by
    ext x
    simp only [mem_inter,mem_union,mem_sdiff]
    constructor
    · intro ⟨hxJ,hxU⟩
      by_cases h : x ∈ M
      · exact Or.inl ⟨hxJ,h⟩
      · exact Or.inr ⟨⟨hxU,fun h' => h'.elim (fun hL => hPartition x hL hxJ) h⟩,hxJ⟩
    · rintro (⟨hxJ,hxM⟩ | ⟨⟨hxU,_⟩,hxJ⟩)
      · exact ⟨hxJ,hMU hxM⟩
      · exact ⟨hxJ,hxU⟩
  have hDisj : Disjoint (K.anchors ∩ M) ((U \ (L ∪ M)) ∩ K.anchors) := Finset.disjoint_left.mpr
    (fun _ ha hb => (mem_sdiff.mp (mem_inter.mp hb).1).2 (mem_union_right _ (mem_inter.mp ha).2))
  have hS6 := K.selected_eight
  change (K.anchors ∩ U).card = 6 at hS6
  rw [hSelected,card_union_of_disjoint hDisj] at hS6
  have hSplit := card_sdiff_add_card_inter (U \ (L ∪ M)) K.anchors
  change D.card + _ = _ at hSplit
  have hPairs : M.card = 2 * (K.anchors ∩ M).card := K.pair_member_count ctx hH hAlpha hP huH hu8 hpH hp8 hup
  have hLMU := card_le_card (union_subset hLU hMU)
  rw [card_union_of_disjoint hLM,show U.card = 9 from h9] at hLMU
  omega

#print axioms NineMixedProbe.leaf_count
end Erdos151.Order67
