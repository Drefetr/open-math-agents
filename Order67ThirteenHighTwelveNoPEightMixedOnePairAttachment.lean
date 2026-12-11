import Order67ThirteenHighTwelveNoPEightMixedOnePairCenters

/-! The inactive companion is bare to each single center. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)

open Classical in
theorem rank_twelve_no_p_eight_one_pair_attachment {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h8 : (H.filter fun x => spokes G H x = 8).card = 8)
    (hM2 : (noPEightPairMembers G H).card = 2) :
    let U := H.filter fun x => spokes G H x = 8
    let X := H \ U
    let L := noPMixedLeaves G H
    ∀ z ∈ X, X.filter (fun p => (L p).card = 0) = {z} →
      (∃ p ∈ X, (L p).card = 2) → ∀ t ∈ X, (L t).card = 1 → Bare G z t := by
  intro U X L z hz hZ hSome t ht ht1
  obtain ⟨p,hp,hp2⟩ := hSome
  obtain ⟨u,hu⟩ := card_pos.mp (by rw [hp2]; decide : 0 < (L p).card)
  obtain ⟨K⟩ := rank_twelve_no_p_eight_probe_at_leaf ctx hH hAlpha hP h8 hp hu
  obtain ⟨huU,hpu⟩ := mem_filter.mp hu
  obtain ⟨huH,hu8⟩ := mem_filter.mp huU
  obtain ⟨hpH,hpU⟩ := mem_sdiff.mp hp
  have hp8 : spokes G H p ≠ 8 := fun h => hpU (mem_filter.mpr ⟨hpH,h⟩)
  obtain ⟨hFive,_,_,hRow,q,hq,hq0,hT,_,_⟩ :=
    K.one_pair_double_constraints ctx hH hAlpha hP h8 huH hu8 hpH hp8 (flipBare hpu) hM2 hp2
  have hqz : q = z := mem_singleton.mp (hZ ▸ mem_filter.mpr ⟨mem_of_mem_erase hq,hq0⟩)
  subst q
  have hz0 : (L z).card = 0 := hq0
  obtain ⟨htH,htU⟩ := mem_sdiff.mp ht
  have htp : t ≠ p := fun e => by rw [e,hp2] at ht1; omega
  have htz : t ≠ z := fun e => by rw [e,hz0] at ht1; omega
  have htJ : t ∉ K.anchors := fun h => by
    have he := hT ▸ (show t ∈ K.anchors ∩ X from mem_inter.mpr ⟨h,ht⟩)
    exact (mem_insert.mp he).elim htp (fun h => htz (mem_singleton.mp h))
  have htu : t ≠ u := fun h => htU (h.symm ▸ huU)
  have hCol := (K.five_spokes_and_columns hFive).2 t (mem_erase.mpr ⟨htu,mem_sdiff.mpr ⟨htH,htJ⟩⟩)
  change (if t ∈ U then 1 else 2) ≤ _ at hCol
  rw [if_neg htU] at hCol
  have hColumn := K.exterior_column_split t
  change _ = (K.anchors ∩ L t).card + bareContacts G (K.anchors ∩ X) t at hColumn
  have hSmall := card_le_card (inter_subset_right : K.anchors ∩ L t ⊆ L t)
  have hNo : ¬ Bare G t p := fun h => htU (mem_filter.mp (hRow ▸ mem_filter.mpr ⟨htH,flipBare h⟩)).1
  by_contra h
  have hNoZ : ¬ Bare G t z := fun hh => h (flipBare hh)
  have hEmpty : ({p,z} : Finset (Fin 67)).filter (Bare G t) = ∅ := by
    simp [filter_insert,filter_singleton,hNo,hNoZ]
  rw [hT] at hColumn
  change _ = (K.anchors ∩ L t).card + (({p,z} : Finset (Fin 67)).filter (Bare G t)).card at hColumn
  rw [hEmpty,card_empty] at hColumn
  omega

#print axioms rank_twelve_no_p_eight_one_pair_attachment
end Erdos151.Order67
