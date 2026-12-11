import Order67ThirteenHighTwelveNoPNineMixedLeafCount

/-! Each exterior column consists of its selected leaves and possibly the chosen center. -/
namespace Erdos151.Order67.NineMixedProbe

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p : Fin 67}

open Classical in
theorem selected_center_row (K : NineMixedProbe G H u p) (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8) :
    K.anchors ∩ H = insert p (K.anchors ∩ H.filter (fun x => spokes G H x = 8)) := by
  let U := H.filter fun x => spokes G H x = 8
  ext x
  constructor
  · intro hx
    obtain ⟨hxJ,hxH⟩ := mem_inter.mp hx
    by_cases hxU : x ∈ U
    · exact mem_insert_of_mem (mem_inter.mpr ⟨hxJ,hxU⟩)
    · have hxX : x ∈ K.anchors ∩ (H \ H.filter (fun x => spokes G H x = 8)) :=
        mem_inter.mpr ⟨hxJ,mem_sdiff.mpr ⟨hxH,hxU⟩⟩
      exact mem_insert.mpr (Or.inl (mem_singleton.mp (K.exterior ▸ hxX)))
  · intro hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_inter.mpr ⟨K.exterior_selected,hpH⟩
    · exact mem_inter.mpr ⟨(mem_inter.mp hx).1,(mem_filter.mp (mem_inter.mp hx).2).1⟩

open Classical in
theorem exterior_column (K : NineMixedProbe G H u p) (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8) (q : Fin 67) :
    bareContacts G (K.anchors ∩ H) q = (K.anchors ∩ noPMixedLeaves G H q).card + (if Bare G q p then 1 else 0) := by
  let U := H.filter fun x => spokes G H x = 8
  let T := K.anchors ∩ U
  have hpT : p ∉ T := fun h => hp8 (mem_filter.mp (mem_inter.mp h).2).2
  have hRow := K.selected_center_row hpH hp8
  change K.anchors ∩ H = insert p T at hRow
  have hLeaf : T.filter (Bare G q) = K.anchors ∩ noPMixedLeaves G H q := by
    ext x
    simp only [T,U,noPMixedLeaves,mem_filter,mem_inter]
    tauto
  unfold bareContacts
  rw [hRow,filter_insert,hLeaf]
  by_cases h : Bare G q p
  · have hpNo : p ∉ K.anchors ∩ noPMixedLeaves G H q := fun h' =>
      hp8 (mem_filter.mp (mem_filter.mp (mem_inter.mp h').2).1).2
    rw [if_pos h,if_pos h,card_insert_of_notMem hpNo]
  · simp [h]

open Classical in
theorem omitted_other_leaf_short (K : NineMixedProbe G H u p)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    {q t : Fin 67} (hpH : p ∈ H) (hqH : q ∈ H) (hq8 : spokes G H q ≠ 8) (hqNe : q ≠ p)
    (huL : u ∈ noPMixedLeaves G H p) (htL : t ∈ noPMixedLeaves G H q) (htJ : t ∉ K.anchors) :
    t ∈ (H \ K.anchors).erase u ∧ 0 < nineMixedShortage G H K.anchors t := by
  have htU := (mem_filter.mp htL).1
  have htH := (mem_filter.mp htU).1
  have htP : t ∉ noPMixedLeaves G H p := fun h => Finset.disjoint_left.mp
    (no_p_mixed_leaves_disjoint ctx hH hAlpha hP hqH hpH hqNe) htL h
  have htM : t ∉ noPEightPairMembers G H := fun h => Finset.disjoint_left.mp
    (no_p_mixed_leaf_set_disjoint_pairs ctx hH hAlpha hP hqH hq8) htL h
  exact ⟨mem_erase.mpr ⟨fun h => htP (h.symm ▸ huL),mem_sdiff.mpr ⟨htH,htJ⟩⟩,
    K.other_omitted_eight_is_short htU htP htM⟩

#print axioms exterior_column
end Erdos151.Order67.NineMixedProbe

namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut)

open Classical in
theorem no_p_seven_spoke_two_leaf_row
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (hp7 : spokes G H p = 7) (hp9 : bareDegree G p ≤ 9) (hL : (noPMixedLeaves G H p).card = 2) :
    H.filter (Bare G p) = noPMixedLeaves G H p ∧ bareDegree G p = 9 := by
  have hSub : noPMixedLeaves G H p ⊆ H.filter (Bare G p) := filter_subset_filter _ (filter_subset _ _)
  have hLe := card_le_card hSub
  change (noPMixedLeaves G H p).card ≤ bareContacts G H p at hLe
  obtain ⟨hAdd,hEq⟩ := bare_row_cut (G := G) (H := H) p
  exact ⟨(eq_of_subset_of_card_le hSub (show bareContacts G H p ≤ (noPMixedLeaves G H p).card from by omega)).symm,by omega⟩

open Classical in
theorem no_p_seven_spoke_one_leaf_exterior_row
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q : Fin 67}
    (hp7 : spokes G H p = 7) (hp9 : bareDegree G p ≤ 9) (hL : (noPMixedLeaves G H p).card = 1)
    (hqH : q ∈ H) (hq8 : spokes G H q ≠ 8) (hpq : Bare G p q) :
    H.filter (Bare G p) = insert q (noPMixedLeaves G H p) := by
  have hSub : insert q (noPMixedLeaves G H p) ⊆ H.filter (Bare G p) := insert_subset
    (mem_filter.mpr ⟨hqH,hpq⟩) (filter_subset_filter _ (filter_subset _ _))
  have hNoL : q ∉ noPMixedLeaves G H p := fun h => hq8 (mem_filter.mp (mem_filter.mp h).1).2
  symm
  apply eq_of_subset_of_card_le hSub
  rw [card_insert_of_notMem hNoL,hL]
  change bareContacts G H p ≤ 2
  obtain ⟨hAdd,hEq⟩ := bare_row_cut (G := G) (H := H) p
  omega

end Erdos151.Order67
