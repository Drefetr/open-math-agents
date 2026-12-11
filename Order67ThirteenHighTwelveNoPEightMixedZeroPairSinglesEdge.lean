import Order67ThirteenHighTwelveNoPEightMixedZeroPairFourStarsImpossible

/-! With three double centers and two singles, a five-mark probe forces the singles' bare edge. -/
namespace Erdos151.Order67.EightMixedProbe

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)

open Classical in
theorem zero_pair_five_forces_singles_bare {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p : Fin 67}
    (K : EightMixedProbe G H u p) (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (h8 : (H.filter fun x => spokes G H x = 8).card = 8)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8) (hup : Bare G u p)
    (hM0 : (noPEightPairMembers G H).card = 0)
    (hFive : (K.anchors ∩ H.filter (fun x => spokes G H x = 8)).card = 5) :
    let X := H \ H.filter fun x => spokes G H x = 8
    let L := noPMixedLeaves G H
    ∀ d ∈ X, ∀ e ∈ X, d ≠ e → X.filter (fun q => (L q).card = 1) = {d,e} → Bare G d e := by
  intro X L d hd e he hde hSingles
  let U := H.filter fun x => spokes G H x = 8
  let J := K.anchors
  let T := J ∩ X
  have hpX : p ∈ X := mem_sdiff.mpr ⟨hpH,fun h => hp8 (mem_filter.mp h).2⟩
  obtain ⟨q,hq,hT⟩ := K.five_exterior_pair hH h8 huH hu8 hpH hp8 hFive
  have hqX := mem_of_mem_erase hq
  have hPair : T = {p,q} := hT
  have hCount := (K.five_companion_leaf_count ctx hH hAlpha hP h8 huH hu8 hpH hp8 hup hFive hq hT).2
  change (L p).card + (L q).card + (noPEightPairMembers G H).card / 2 = 3 at hCount
  have hpLo := rank_twelve_no_p_eight_center_bound ctx hH hAlpha hP h8 hpX
  have hqLo := rank_twelve_no_p_eight_center_bound ctx hH hAlpha hP h8 hqX
  change (L p).card ≤ 2 at hpLo
  change (L q).card ≤ 2 at hqLo
  have hRow (a : Fin 67) (ha : a ∈ T) (ha2 : (L a).card = 2) : H.filter (Bare G a) = L a := by
    obtain ⟨hB,hC⟩ := K.five_center_grade ctx hH hAlpha hP h8 hpH hup hFive a ha
    apply (eq_of_subset_of_card_le (filter_subset_filter _ (filter_subset _ _) : L a ⊆ H.filter (Bare G a)) ?_).symm
    obtain ⟨hCut,hR⟩ := ManyHigh.bare_row_cut (G := G) (H := H) a
    rw [hR,hB,hC] at hCut
    change bareContacts G H a ≤ (L a).card
    omega
  have hEdge (a b t : Fin 67) (hTab : T = {a,b}) (ha2 : (L a).card = 2)
      (htX : t ∈ X) (hta : t ≠ a) (htb : t ≠ b) (ht1 : (L t).card = 1) : Bare G b t := by
    have haT : a ∈ T := hTab.symm ▸ mem_insert_self _ _
    have hRa := hRow a haT ha2
    obtain ⟨htH,htU⟩ := mem_sdiff.mp htX
    have htJ : t ∉ J := fun h => by
      have hMem := hTab ▸ (show t ∈ T from mem_inter.mpr ⟨h,htX⟩)
      exact (mem_insert.mp hMem).elim hta (fun e => htb (mem_singleton.mp e))
    have htu : t ≠ u := fun h => htU (h.symm ▸ mem_filter.mpr ⟨huH,hu8⟩)
    have hCol := (K.five_spokes_and_columns hFive).2 t (mem_erase.mpr ⟨htu,mem_sdiff.mpr ⟨htH,htJ⟩⟩)
    change (if t ∈ U then 1 else 2) ≤ _ at hCol
    rw [if_neg htU] at hCol
    have hColSplit := K.exterior_column_split t
    change _ = (J ∩ L t).card + bareContacts G T t at hColSplit
    have hSmall := card_le_card (inter_subset_right : J ∩ L t ⊆ L t)
    have hA : ¬ Bare G t a := fun h => htU (mem_filter.mp (hRa ▸ mem_filter.mpr ⟨htH,flipBare h⟩)).1
    by_contra h
    have hB : ¬ Bare G t b := fun hb => h (flipBare hb)
    have hNone : ({a,b} : Finset (Fin 67)).filter (Bare G t) = ∅ := by simp [filter_insert,filter_singleton,hA,hB]
    rw [hTab] at hColSplit
    change _ = (J ∩ L t).card + (({a,b} : Finset (Fin 67)).filter (Bare G t)).card at hColSplit
    rw [hNone,card_empty] at hColSplit
    omega
  have hdS : d ∈ X.filter (fun q => (L q).card = 1) := hSingles.symm ▸ mem_insert_self _ _
  have heS : e ∈ X.filter (fun q => (L q).card = 1) := hSingles.symm ▸ mem_insert_of_mem (mem_singleton_self e)
  have hd1 := (mem_filter.mp hdS).2
  have he1 := (mem_filter.mp heS).2
  have hApply (a b : Fin 67) (hTab : T = {a,b}) (ha2 : (L a).card = 2) (hbX : b ∈ X) (hb1 : (L b).card = 1) :
      Bare G d e := by
    have hMem := hSingles ▸ (show b ∈ X.filter (fun x => (L x).card = 1) from mem_filter.mpr ⟨hbX,hb1⟩)
    rcases mem_insert.mp hMem with hh | hh
    · subst b
      have hea : e ≠ a := fun h => by rw [h,ha2] at he1; omega
      exact hEdge a d e hTab ha2 he hea hde.symm he1
    · have hb := mem_singleton.mp hh
      subst b
      have hda : d ≠ a := fun h => by rw [h,ha2] at hd1; omega
      exact flipBare (hEdge a e d hTab ha2 hd hda hde hd1)
  rcases (show ((L p).card = 2 ∧ (L q).card = 1) ∨ ((L q).card = 2 ∧ (L p).card = 1) by omega) with h | h
  · exact hApply p q hPair h.1 hqX h.2
  · exact hApply q p (hPair.trans (pair_comm p q)) h.1 hpX h.2

#print axioms zero_pair_five_forces_singles_bare
end Erdos151.Order67.EightMixedProbe
