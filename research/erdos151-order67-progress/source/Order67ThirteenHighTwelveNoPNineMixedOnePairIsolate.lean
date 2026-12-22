import Order67ThirteenHighTwelveNoPNineMixedOnePair

/-! The two single-leaf centers exhaust each other's exterior capacity. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open ManyHigh (bare_row_cut)
open RankTwelveCrossing (flipBare)

open Classical in
private theorem nine_mixed_one_pair_isolate_single_row
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q x : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h9 : (H.filter fun x => spokes G H x = 8).card = 9)
    (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8) (hqH : q ∈ H) (hq8 : spokes G H q ≠ 8) (hqp : q ≠ p)
    (hp1 : (noPMixedLeaves G H p).card = 1) (hq1 : (noPMixedLeaves G H q).card = 1)
    (hM2 : (noPEightPairMembers G H).card = 2) (hx : x ∈ noPEightIsolates G H) :
    H.filter (Bare G p) = insert q (noPMixedLeaves G H p) := by
  obtain ⟨t,ht⟩ := card_pos.mp (by rw [hp1]; decide : 0 < (noPMixedLeaves G H p).card)
  obtain ⟨htH,ht8⟩ := mem_filter.mp (mem_filter.mp ht).1
  have htp := flipBare (mem_filter.mp ht).2
  obtain ⟨K⟩ := NineMixedProbe.exists_probe ctx hH hAlpha hP h9 htH ht8 hpH hp8 htp.1
  obtain ⟨hp7,hp9⟩ := K.one_leaf_one_pair_label ctx hH hAlpha hP h9 htH ht8 hpH hp8 htp hp1 hM2
  have hxJ : x ∉ K.anchors := fun h => by
    have hh := (K.exterior_type_of_selected_isolate ctx hH hAlpha hP h9 hpH hp8 htp hx h).1
    omega
  obtain ⟨hxU,hx0⟩ := mem_filter.mp hx
  obtain ⟨hxH,hx8⟩ := mem_filter.mp hxU
  have hxL : x ∉ noPMixedLeaves G H p := fun h => no_p_eight_isolate_not_mixed_leaf_or_pair hx hpH (mem_union_left _ h)
  have hxCut : x ∈ (H \ K.anchors).erase t := mem_erase.mpr
    ⟨fun h => hxL (h.symm ▸ ht),mem_sdiff.mpr ⟨hxH,hxJ⟩⟩
  have hqCut : q ∈ (H \ K.anchors).erase t := mem_erase.mpr
    ⟨fun h => hq8 (h.symm ▸ ht8),mem_sdiff.mpr ⟨hqH,K.other_exterior_omitted hqH hq8 hqp⟩⟩
  have hFull := (K.shortage_consumes_budget hxCut (K.zero_high_contacts_short hx0)).2.2 q hqCut
    (fun h => hq8 (h.symm ▸ hx8))
  simp only [nineMixedShortage,if_neg hq8] at hFull
  have hCross := K.exterior_column hpH hp8 q
  have hCap := card_le_card (show K.anchors ∩ noPMixedLeaves G H q ⊆ noPMixedLeaves G H q from inter_subset_right)
  rw [hq1] at hCap
  have hqpB : Bare G q p := by
    by_contra h
    rw [if_neg h] at hCross
    omega
  have hSub : insert q (noPMixedLeaves G H p) ⊆ H.filter (Bare G p) := insert_subset
    (mem_filter.mpr ⟨hqH,flipBare hqpB⟩) (filter_subset_filter _ (filter_subset _ _))
  have hNoL : q ∉ noPMixedLeaves G H p := fun h => hq8 (mem_filter.mp (mem_filter.mp h).1).2
  symm
  apply eq_of_subset_of_card_le hSub
  rw [card_insert_of_notMem hNoL,hp1]
  change bareContacts G H p ≤ 2
  obtain ⟨hAdd,hEq⟩ := bare_row_cut (G := G) (H := H) p
  omega

open Classical in
theorem rank_twelve_no_p_nine_one_pair_one_isolate_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h9 : (H.filter fun x => spokes G H x = 8).card = 9)
    (hM2 : (noPEightPairMembers G H).card = 2) (hI1 : (noPEightIsolates G H).card = 1) : False := by
  let U := H.filter fun x => spokes G H x = 8
  let X := H \ U
  let L := noPMixedLeaves G H
  let S := X.filter (fun p => (L p).card = 1)
  obtain ⟨hX4,hType,hS⟩ := rank_twelve_no_p_nine_one_pair_leaf_counts ctx hH hAlpha hP h9 hM2
  change X.card = 4 at hX4
  change ∀ p ∈ X, (L p).card = 1 ∨ (L p).card = 2 at hType
  change S.card = 1 + (noPEightIsolates G H).card at hS
  rw [hI1] at hS
  obtain ⟨p,q,hpq,hPQ⟩ := card_eq_two.mp hS
  have hpS : p ∈ S := hPQ.symm ▸ mem_insert_self _ _
  have hqS : q ∈ S := hPQ.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨hpX,hp1⟩ := mem_filter.mp hpS
  obtain ⟨hqX,hq1⟩ := mem_filter.mp hqS
  have hXSp {x : Fin 67} (hx : x ∈ X) : spokes G H x ≠ 8 :=
    fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩)
  have hpH := (mem_sdiff.mp hpX).1
  have hqH := (mem_sdiff.mp hqX).1
  have hR : (X \ S).card = 2 := by
    rw [card_sdiff_of_subset (show S ⊆ X from filter_subset _ _),hX4,hS]
  obtain ⟨r,hr⟩ := card_pos.mp (by rw [hR]; decide : 0 < (X \ S).card)
  obtain ⟨hrX,hrS⟩ := mem_sdiff.mp hr
  have hrH := (mem_sdiff.mp hrX).1
  have hr8 := hXSp hrX
  have hrp : r ≠ p := fun he => hrS (he.symm ▸ hpS)
  have hrq : r ≠ q := fun he => hrS (he.symm ▸ hqS)
  have hr2 := (hType r hrX).resolve_left (fun h => hrS (mem_filter.mpr ⟨hrX,h⟩))
  obtain ⟨x,hx⟩ := card_pos.mp (by rw [hI1]; decide : 0 < (noPEightIsolates G H).card)
  have hpRow := nine_mixed_one_pair_isolate_single_row ctx hH hAlpha hP h9 hpH (hXSp hpX) hqH (hXSp hqX)
    hpq.symm hp1 hq1 hM2 hx
  have hqRow := nine_mixed_one_pair_isolate_single_row ctx hH hAlpha hP h9 hqH (hXSp hqX) hpH (hXSp hpX)
    hpq hq1 hp1 hM2 hx
  have hrpNo : ¬ Bare G r p := by
    intro h
    have hh := hpRow ▸ (show r ∈ H.filter (Bare G p) from mem_filter.mpr ⟨hrH,flipBare h⟩)
    exact (mem_insert.mp hh).elim hrq (fun hrL => hr8 (mem_filter.mp (mem_filter.mp hrL).1).2)
  have hrqNo : ¬ Bare G r q := by
    intro h
    have hh := hqRow ▸ (show r ∈ H.filter (Bare G q) from mem_filter.mpr ⟨hrH,flipBare h⟩)
    exact (mem_insert.mp hh).elim hrp (fun hrL => hr8 (mem_filter.mp (mem_filter.mp hrL).1).2)
  have hrC : bareContacts G X r ≤ 1 := by
    have hSub : X.filter (Bare G r) ⊆ ((X.erase p).erase q).erase r := by
      intro z hz
      obtain ⟨hzX,hrz⟩ := mem_filter.mp hz
      exact mem_erase.mpr ⟨hrz.1.ne.symm,mem_erase.mpr
        ⟨fun he => hrqNo (he ▸ hrz),mem_erase.mpr ⟨fun he => hrpNo (he ▸ hrz),hzX⟩⟩⟩
    have hC := card_le_card hSub
    rw [card_erase_of_mem (mem_erase.mpr ⟨hrq,mem_erase.mpr ⟨hrp,hrX⟩⟩),
      card_erase_of_mem (mem_erase.mpr ⟨hpq.symm,hqX⟩),card_erase_of_mem hpX,hX4] at hC
    exact hC
  obtain ⟨t,ht⟩ := card_pos.mp (by rw [hr2]; decide : 0 < (L r).card)
  obtain ⟨htH,ht8⟩ := mem_filter.mp (mem_filter.mp ht).1
  have htr := flipBare (mem_filter.mp ht).2
  obtain ⟨K⟩ := NineMixedProbe.exists_probe ctx hH hAlpha hP h9 htH ht8 hrH hr8 htr.1
  have hxJ := K.two_leaves_one_pair_omits_no_other_eight ctx hH hAlpha hP h9 htH ht8 hrH hr8 htr hr2 hM2
    (mem_sdiff.mpr ⟨(mem_filter.mp hx).1,no_p_eight_isolate_not_mixed_leaf_or_pair hx hrH⟩)
  obtain ⟨hrB,hrSp⟩ := K.exterior_type_of_selected_isolate ctx hH hAlpha hP h9 hrH hr8 htr hx hxJ
  obtain ⟨hAdd,hEq⟩ := bare_row_cut (G := G) (H := H) r
  have hPart := bareContacts_partition (G := G) (I := H) (H := U) r
  rw [inter_eq_right.mpr (show U ⊆ H from filter_subset _ _)] at hPart
  change bareContacts G X r + bareContacts G U r = bareContacts G H r at hPart
  change bareContacts G U r = 2 at hr2
  omega

#print axioms rank_twelve_no_p_nine_one_pair_one_isolate_impossible
end Erdos151.Order67
