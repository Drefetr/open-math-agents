import Order67ThirteenHighTwelveNoPNineMixedTripleStar
import Order67ThirteenHighTwelveNoPTenMixedSixByThreeSaturationRound4

/-! A small-center terminal cannot choose any leaf from the triple star. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)

open Classical in
private theorem six_leaf_two_contacts_avoid_pair
    {G : SimpleGraph (Fin 67)} {W C A : Finset (Fin 67)} (hW : W.card = 6) (hC : C.card = 3)
    (hA : A.card = 2) (hSub : A ⊆ W)
    (hMeet : ∀ w ∈ W, 1 ≤ bareContacts G C w) (hCap : ∀ l ∈ C, bareContacts G W l ≤ 2) :
    ∃ l ∈ C, bareContacts G W l = 2 ∧ bareContacts G A l = 0 := by
  obtain ⟨hCols,hRows⟩ := rank_twelve_no_p_ten_mixed_six_by_three_saturation_round4 hW hC hMeet hCap
  have hSum : (∑ l ∈ C, bareContacts G A l) = 2 := by
    rw [sum_bareContacts_comm C A,sum_congr rfl (fun a ha => hRows a (hSub ha)),sum_const,smul_eq_mul,hA]
  by_contra! hn
  have hL (l : Fin 67) (hl : l ∈ C) : 1 ≤ bareContacts G A l := by
    have hPos := hn l hl (hCols l hl)
    omega
  have h := sum_le_sum hL
  rw [sum_const,smul_eq_mul,hC,hSum] at h
  omega

open Classical in
theorem rank_twelve_no_p_nine_zero_pairs_zero_isolates_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h9 : (H.filter fun x => spokes G H x = 8).card = 9)
    (hM0 : (noPEightPairMembers G H).card = 0) (hI0 : (noPEightIsolates G H).card = 0) : False := by
  let U := H.filter fun x => spokes G H x = 8
  let X := H \ U
  let L := noPMixedLeaves G H
  let M := noPEightPairMembers G H
  obtain ⟨hX4,w,hw,hw3,hLC⟩ := rank_twelve_no_p_nine_triple_star_profile ctx hH hAlpha hP h9 hM0 hI0
  change X.card = 4 at hX4
  change w ∈ X at hw
  change (L w).card = 3 at hw3
  change ∀ q ∈ X.erase w, (L q).card = 2 at hLC
  change M.card = 0 at hM0
  let B := X.erase w
  let W := B.biUnion L
  have hB3 : B.card = 3 := by change (X.erase w).card = 3; rw [card_erase_of_mem hw,hX4]
  have hXH : X ⊆ H := sdiff_subset
  have hExt {p : Fin 67} (hp : p ∈ X) : spokes G H p ≠ 8 :=
    fun h => (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨hXH hp,h⟩)
  have hD : (B : Set (Fin 67)).PairwiseDisjoint L := fun _ ha _ hb h =>
    no_p_mixed_leaves_disjoint ctx hH hAlpha hP (hXH (mem_of_mem_erase ha)) (hXH (mem_of_mem_erase hb)) h
  have hW6 : W.card = 6 := by
    change (B.biUnion L).card = 6
    rw [card_biUnion hD,sum_congr rfl hLC,sum_const,smul_eq_mul,hB3]
  obtain ⟨hRows,hw9⟩ := rank_twelve_no_p_nine_triple_star_rows ctx hH hAlpha hP h9 hM0 hw hw3 hLC
  obtain ⟨q,hq⟩ := card_pos.mp (by rw [hB3]; decide : 0 < B.card)
  have hqX := mem_of_mem_erase hq
  have hqH := hXH hqX
  have hq8 := hExt hqX
  obtain ⟨t,ht⟩ := card_pos.mp (by rw [hLC q hq]; decide : 0 < (L q).card)
  obtain ⟨htH,ht8⟩ := mem_filter.mp (mem_filter.mp ht).1
  have htq := flipBare (mem_filter.mp ht).2
  obtain ⟨K⟩ := NineMixedProbe.exists_probe ctx hH hAlpha hP h9 htH ht8 hqH hq8 htq.1
  have hSel (p : Fin 67) (hp : p ∈ B) (hpq : p ≠ q) : L p ⊆ K.anchors := by
    have hpX := mem_of_mem_erase hp
    have hpH := hXH hpX
    have hp8 := hExt hpX
    have hNo : ¬ Bare G p q := by
      intro h
      have hQ : q ∈ H.filter (Bare G p) := mem_filter.mpr ⟨hqH,h⟩
      have hQL : q ∈ noPMixedLeaves G H p := (hRows p hp).1 ▸ hQ
      exact hq8 (mem_filter.mp (mem_filter.mp hQL).1).2
    exact K.selects_double_leaves_of_other_center ctx hH hAlpha hP hqH hq8 hpH hp8 hpq ht (hLC p hp) hNo
  have hNoM (x : Fin 67) : x ∉ M := fun h => by have hPos : 0 < M.card := card_pos.mpr ⟨x,h⟩; omega
  let D := (U \ (L q ∪ M)) \ K.anchors
  have hEq := (K.leaf_count ctx hH hAlpha hP h9 htH ht8 hqH hq8 htq).2.1
  change (L q).card + M.card / 2 + D.card = 3 at hEq
  have hD1 : D.card = 1 := by have h := hLC q hq; omega
  have hwH := hXH hw
  have hw8 := hExt hw
  have hwLQ := no_p_mixed_leaves_disjoint ctx hH hAlpha hP hwH hqH (mem_erase.mp hq).1.symm
  have hCover : L w ⊆ D := by
    intro u hu
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp hu).1,fun h =>
      (mem_union.mp h).elim (Finset.disjoint_left.mp hwLQ hu) (hNoM u)⟩,?_⟩
    intro huJ
    obtain ⟨huH,hu8⟩ := mem_filter.mp (mem_filter.mp hu).1
    have huw := flipBare (mem_filter.mp hu).2
    obtain ⟨J⟩ := NineMixedProbe.exists_probe ctx hH hAlpha hP h9 huH hu8 hwH hw8 huw.1
    let C := ((lows H).filter (Bare G u)) \ J.anchors
    let E := (U \ (L w ∪ M)) \ J.anchors
    have hjCount := (J.leaf_count ctx hH hAlpha hP h9 huH hu8 hwH hw8 huw).2.1
    change (L w).card + M.card / 2 + E.card = 3 at hjCount
    have hE0 : E.card = 0 := by omega
    have hWJ : W ⊆ J.anchors := by
      intro y hy
      obtain ⟨p,hp,hyp⟩ := mem_biUnion.mp hy
      by_contra hn
      have hNone : y ∉ L w := fun h => Finset.disjoint_left.mp
        (no_p_mixed_leaves_disjoint ctx hH hAlpha hP (hXH (mem_of_mem_erase hp)) hwH (mem_erase.mp hp).1) hyp h
      have hMem : y ∈ E := mem_sdiff.mpr
        ⟨mem_sdiff.mpr ⟨(mem_filter.mp hyp).1,fun h => (mem_union.mp h).elim hNone (hNoM y)⟩,hn⟩
      exact (Nat.ne_of_gt (card_pos.mpr ⟨y,hMem⟩)) hE0
    have hMeet (y : Fin 67) (hy : y ∈ W) : 1 ≤ bareContacts G C y := by
      obtain ⟨p,hp,hyp⟩ := mem_biUnion.mp hy
      obtain ⟨l,hl,hyl⟩ := J.selected_other_leaf_meets_discarded ctx hH hAlpha hP hwH hw8
        (hXH (mem_of_mem_erase hp)) (mem_erase.mp hp).1 hu hyp (hWJ hy)
      exact card_pos.mpr ⟨l,mem_filter.mpr ⟨hl,hyl⟩⟩
    have hCap (l : Fin 67) (hl : l ∈ C) : bareContacts G W l ≤ 2 := by
      have hlH : l ∉ H := (mem_sdiff.mp (mem_filter.mp (mem_sdiff.mp hl).1).1).2
      exact (card_le_card (filter_subset_filter _ hWJ)).trans
        (J.bare_edge_no_low_excess ctx hH hAlpha hP huH hwH huw hw9.le l hlH)
    have hQW : L q ⊆ W := fun _ h => mem_biUnion.mpr ⟨q,hq,h⟩
    obtain ⟨l,hl,hL2,hAvoid⟩ := six_leaf_two_contacts_avoid_pair hW6 (J.discarded_spoke_card hu8) (hLC q hq) hQW hMeet hCap
    have hlH : l ∉ H := (mem_sdiff.mp (mem_filter.mp (mem_sdiff.mp hl).1).1).2
    have hNoQ : (L q).filter (Bare G l) = ∅ := card_eq_zero.mp hAvoid
    have hUNot : u ∉ W := by
      intro h
      obtain ⟨p,hp,hup⟩ := mem_biUnion.mp h
      exact Finset.disjoint_left.mp (no_p_mixed_leaves_disjoint ctx hH hAlpha hP hwH (hXH (mem_of_mem_erase hp))
        (mem_erase.mp hp).1.symm) hu hup
    have hLow : insert u (W.filter (Bare G l)) ⊆ K.anchors.filter (Bare G l) := by
      apply insert_subset (mem_filter.mpr ⟨huJ,flipBare (mem_filter.mp (mem_sdiff.mp hl).1).2⟩)
      intro y hy
      obtain ⟨hyW,hly⟩ := mem_filter.mp hy
      obtain ⟨p,hp,hyp⟩ := mem_biUnion.mp hyW
      have hpq : p ≠ q := by
        intro he
        have hh : y ∈ (L q).filter (Bare G l) := mem_filter.mpr ⟨he ▸ hyp,hly⟩
        simp [hNoQ] at hh
      exact mem_filter.mpr ⟨hSel p hp hpq hyp,hly⟩
    have hCard := card_le_card hLow
    rw [card_insert_of_notMem (fun h => hUNot (mem_filter.mp h).1)] at hCard
    change bareContacts G W l + 1 ≤ bareContacts G K.anchors l at hCard
    have hKcap := K.bare_edge_no_low_excess ctx hH hAlpha hP htH hqH htq (hRows q hq).2.le l hlH
    omega
  have h := card_le_card hCover
  omega

#print axioms rank_twelve_no_p_nine_zero_pairs_zero_isolates_impossible
end Erdos151.Order67
