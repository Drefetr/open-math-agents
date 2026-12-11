import Order67ThirteenHighTwelveNoPNineMixedOnePairGeometry
import Order67ThirteenHighTwelveNoPNineMixedOnePairLowCap
import Order67ThirteenHighTwelveNoPNineMixedDiscarded

/-! The one-leaf center's five selected opposing leaves cannot fit on three discarded spokes. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)

open Classical in
private theorem mixed_discarded_spoke_capacity
    {G : SimpleGraph (Fin 67)} {C W V : Finset (Fin 67)} {t : Fin 67}
    (hC3 : C.card = 3) (hWV : W ⊆ V) (htV : t ∈ V) (htW : t ∉ W)
    (hRow : ∀ l ∈ C, Bare G l t) (hCap : ∀ l ∈ C, bareContacts G V l ≤ 2)
    (hMeet : ∀ y ∈ W, ∃ l ∈ C, Bare G y l) : W.card ≤ 3 := by
  let N (l : Fin 67) := W.filter (Bare G l)
  have hCover : W ⊆ C.biUnion N := fun y hy => by
    obtain ⟨l,hl,hyl⟩ := hMeet y hy
    exact mem_biUnion.mpr ⟨l,hl,mem_filter.mpr ⟨hy,flipBare hyl⟩⟩
  have hN (l : Fin 67) (hl : l ∈ C) : (N l).card ≤ 1 := by
    have hSub : insert t (N l) ⊆ V.filter (Bare G l) := insert_subset (mem_filter.mpr ⟨htV,hRow l hl⟩)
      (fun y hy => mem_filter.mpr ⟨hWV (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩)
    have h := card_le_card hSub
    rw [card_insert_of_notMem (fun h' => htW (mem_filter.mp h').1)] at h
    have hLe : (N l).card + 1 ≤ bareContacts G V l := h
    exact Nat.le_of_add_le_add_right (hLe.trans (hCap l hl))
  have hMass := (card_le_card hCover).trans (card_biUnion_le : (C.biUnion N).card ≤ ∑ l ∈ C, (N l).card)
  have hSmall := sum_le_sum (s := C) (g := fun _ => 1) hN
  rw [sum_const,smul_eq_mul,hC3] at hSmall
  omega

open Classical in
private theorem one_pair_selected_leaf_contradiction
    {G : SimpleGraph (Fin 67)} {H X : Finset (Fin 67)} {t p : Fin 67}
    (K : NineMixedProbe G H t p) (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (h9 : (H.filter fun x => spokes G H x = 8).card = 9)
    (hX : X ⊆ H \ H.filter (fun x => spokes G H x = 8)) (hp : p ∈ X)
    (hB3 : (X.erase p).card = 3) (ht : t ∈ noPMixedLeaves G H p)
    (hM2 : (noPEightPairMembers G H).card = 2)
    (hL : ∀ q ∈ X.erase p, (noPMixedLeaves G H q).card = 2)
    (hGrade : ∀ q ∈ X, bareDegree G q ≤ 9)
    (hA5 : (((X.erase p).biUnion (noPMixedLeaves G H)) ∩ K.anchors).card = 5) : False := by
  let U := H.filter fun x => spokes G H x = 8
  let M := noPEightPairMembers G H
  let L := noPMixedLeaves G H
  let V := X.biUnion L
  let A := ((X.erase p).biUnion L) ∩ K.anchors
  let C := ((lows H).filter (Bare G t)) \ K.anchors
  have hXH : X ⊆ H := hX.trans sdiff_subset
  have hXSp {q : Fin 67} (hq : q ∈ X) : spokes G H q ≠ 8 :=
    fun h => (mem_sdiff.mp (hX hq)).2 (mem_filter.mpr ⟨hXH hq,h⟩)
  have hpH := hXH hp
  have hp8 := hXSp hp
  have ht8 := (mem_filter.mp (mem_filter.mp ht).1).2
  have hDisj : (X : Set (Fin 67)).PairwiseDisjoint L := fun _ ha _ hb h =>
    no_p_mixed_leaves_disjoint ctx hH hAlpha hP (hXH ha) (hXH hb) h
  have hOthers (q : Fin 67) (hq : q ∈ X) (y : Fin 67) (hy : y ∈ (X.erase q).biUnion L) : y ∈ U \ (L q ∪ M) := by
    obtain ⟨r,hr,hyr⟩ := mem_biUnion.mp hy
    refine mem_sdiff.mpr ⟨(mem_filter.mp hyr).1,?_⟩
    intro hh
    have hrX := mem_of_mem_erase hr
    exact (mem_union.mp hh).elim
      (fun h => Finset.disjoint_left.mp (hDisj hrX hq (mem_erase.mp hr).1) hyr h)
      (fun h => Finset.disjoint_left.mp (no_p_mixed_leaf_set_disjoint_pairs ctx hH hAlpha hP (hXH hrX) (hXSp hrX)) hyr h)
  have htA : t ∉ A := K.omits ∘ (fun h => (mem_inter.mp h).2)
  have htV : t ∈ V := mem_biUnion.mpr ⟨p,hp,ht⟩
  have hAV : A ⊆ V := by
    intro y hy
    obtain ⟨q,hq,hyq⟩ := mem_biUnion.mp (mem_inter.mp hy).1
    exact mem_biUnion.mpr ⟨q,mem_of_mem_erase hq,hyq⟩
  have hMeet (y : Fin 67) (hy : y ∈ A) : ∃ l ∈ C, Bare G y l := by
    obtain ⟨hyW,hyJ⟩ := mem_inter.mp hy
    obtain ⟨q,hq,hyq⟩ := mem_biUnion.mp hyW
    exact K.selected_other_leaf_meets_discarded ctx hH hAlpha hP hpH hp8
      (hXH (mem_of_mem_erase hq)) (mem_erase.mp hq).1 ht hyq hyJ
  have hRowLow (l : Fin 67) (hl : l ∈ C) : Bare G l t := flipBare (mem_filter.mp (mem_sdiff.mp hl).1).2
  have hCap (l : Fin 67) (hl : l ∈ C) : bareContacts G V l ≤ 2 := by
    have hlH : l ∉ H := (mem_sdiff.mp (mem_filter.mp (mem_sdiff.mp hl).1).1).2
    apply no_p_mixed_three_other_probe_low_cap ctx hH hAlpha hP hXH hp hB3
    · intro q hq
      have hqX := mem_of_mem_erase hq
      have hqH := hXH hqX
      have hq8 := hXSp hqX
      obtain ⟨y,hy⟩ := card_pos.mp (by rw [hL q hq]; decide : 0 < (L q).card)
      obtain ⟨hyH,hy8⟩ := mem_filter.mp (mem_filter.mp hy).1
      have hyq := flipBare (mem_filter.mp hy).2
      obtain ⟨J⟩ := NineMixedProbe.exists_probe ctx hH hAlpha hP h9 hyH hy8 hqH hq8 hyq.1
      have hj := J.two_leaves_one_pair_omits_no_other_eight ctx hH hAlpha hP h9 hyH hy8 hqH hq8 hyq (hL q hq) hM2
      exact ⟨J.anchors,fun z hz => hj (hOthers q hqX z hz),
        J.bare_edge_no_low_excess ctx hH hAlpha hP hyH hqH hyq (hGrade q hqX) l hlH⟩
    · exact card_pos.mpr ⟨t,mem_filter.mpr ⟨ht,hRowLow l hl⟩⟩
  have h := mixed_discarded_spoke_capacity (K.discarded_spoke_card ht8) hAV htV htA hRowLow hCap hMeet
  change A.card = 5 at hA5
  omega

open Classical in
theorem rank_twelve_no_p_nine_one_pair_zero_isolates_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h9 : (H.filter fun x => spokes G H x = 8).card = 9)
    (hM2 : (noPEightPairMembers G H).card = 2) (hI0 : (noPEightIsolates G H).card = 0) : False := by
  let U := H.filter fun x => spokes G H x = 8
  let X := H \ U
  let M := noPEightPairMembers G H
  let L := noPMixedLeaves G H
  let S := X.filter (fun p => (L p).card = 1)
  obtain ⟨hX4,hType,hS⟩ := rank_twelve_no_p_nine_one_pair_leaf_counts ctx hH hAlpha hP h9 hM2
  change X.card = 4 at hX4
  change ∀ p ∈ X, (L p).card = 1 ∨ (L p).card = 2 at hType
  change S.card = 1 + (noPEightIsolates G H).card at hS
  rw [hI0] at hS
  obtain ⟨p,hPS⟩ := card_eq_one.mp hS
  obtain ⟨hp,hp1⟩ := mem_filter.mp (hPS.symm ▸ mem_singleton_self p)
  let B := X.erase p
  let W := B.biUnion L
  have hB3 : B.card = 3 := by change (X.erase p).card = 3; rw [card_erase_of_mem hp,hX4]
  have hL (q : Fin 67) (hq : q ∈ B) : (L q).card = 2 :=
    (hType q (mem_of_mem_erase hq)).resolve_left (fun h => (mem_erase.mp hq).1
      (mem_singleton.mp (hPS ▸ (show q ∈ S from mem_filter.mpr ⟨mem_of_mem_erase hq,h⟩))))
  have hXH : X ⊆ H := sdiff_subset
  have hXSp {q : Fin 67} (hq : q ∈ X) : spokes G H q ≠ 8 :=
    fun h => (mem_sdiff.mp hq).2 (mem_filter.mpr ⟨hXH hq,h⟩)
  have hpH := hXH hp
  have hp8 := hXSp hp
  have hDisj : (X : Set (Fin 67)).PairwiseDisjoint L := fun _ ha _ hb h =>
    no_p_mixed_leaves_disjoint ctx hH hAlpha hP (hXH ha) (hXH hb) h
  have hDB : (B : Set (Fin 67)).PairwiseDisjoint L := fun _ ha _ hb h => hDisj (mem_of_mem_erase ha) (mem_of_mem_erase hb) h
  have hW6 : W.card = 6 := by
    change (B.biUnion L).card = 6
    rw [card_biUnion hDB,sum_congr rfl hL,sum_const,smul_eq_mul,hB3]
  obtain ⟨t,ht⟩ := card_pos.mp (by rw [hp1]; decide : 0 < (L p).card)
  obtain ⟨htH,ht8⟩ := mem_filter.mp (mem_filter.mp ht).1
  have htp := flipBare (mem_filter.mp ht).2
  obtain ⟨K⟩ := NineMixedProbe.exists_probe ctx hH hAlpha hP h9 htH ht8 hpH hp8 htp.1
  obtain ⟨w,hw,x,hx,hOmit,hRow⟩ := K.one_pair_leaf_omission ctx hH hAlpha hP h9 htH ht8 hpH hp8 htp hp1 hM2 hI0 hL
  have hp9 := (K.one_leaf_one_pair_label ctx hH hAlpha hP h9 htH ht8 hpH hp8 htp hp1 hM2).2
  have hGrade := rank_twelve_no_p_nine_one_pair_link_grade_caps ctx hH hAlpha hP h9 hp hw hp1 hp9 hL hRow
  let D := (U \ (L p ∪ M)) \ K.anchors
  change D = {x} at hOmit
  have hXW : x ∈ W := mem_biUnion.mpr ⟨w,hw,hx⟩
  have hxD : x ∈ D := hOmit.symm ▸ mem_singleton_self x
  have hLost : W \ K.anchors = {x} := by
    apply Subset.antisymm _ (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hXW,(mem_sdiff.mp hxD).2⟩))
    intro y hy
    obtain ⟨q,hq,hyL⟩ := mem_biUnion.mp (mem_sdiff.mp hy).1
    have hqX := mem_of_mem_erase hq
    have hNo : y ∉ L p ∪ M := by
      intro h
      exact (mem_union.mp h).elim
        (fun h => Finset.disjoint_left.mp (hDisj hqX hp (mem_erase.mp hq).1) hyL h)
        (fun h => Finset.disjoint_left.mp (no_p_mixed_leaf_set_disjoint_pairs ctx hH hAlpha hP (hXH hqX) (hXSp hqX)) hyL h)
    exact hOmit ▸ (show y ∈ D from mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp hyL).1,hNo⟩,(mem_sdiff.mp hy).2⟩)
  have hA5 : (W ∩ K.anchors).card = 5 := by
    have h := card_sdiff_add_card_inter W K.anchors
    rw [hLost,card_singleton,hW6] at h
    omega
  exact one_pair_selected_leaf_contradiction K ctx hH hAlpha hP h9 (fun _ h => h) hp hB3 ht hM2 hL hGrade hA5

#print axioms rank_twelve_no_p_nine_one_pair_zero_isolates_impossible
end Erdos151.Order67
