import Order67ThirteenHighTwelveNoPNineMixedActive
import Order67ThirteenHighTwelveNoPNineMixedIsolates
import Order67ThirteenHighTwelveNoPNineMixedColumns

/-! With one pair, the number of one-leaf centers is one more than the isolate count. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open ManyHigh (bare_row_cut)
open RankTwelveCrossing (flipBare)

open Classical in
theorem rank_twelve_no_p_nine_one_pair_leaf_counts
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h9 : (H.filter fun x => spokes G H x = 8).card = 9)
    (hM2 : (noPEightPairMembers G H).card = 2) :
    let X := H \ H.filter (fun x => spokes G H x = 8)
    let L := noPMixedLeaves G H
    let S := X.filter (fun p => (L p).card = 1)
    X.card = 4 ∧ (∀ p ∈ X, (L p).card = 1 ∨ (L p).card = 2) ∧
      S.card = 1 + (noPEightIsolates G H).card := by
  intro X L S
  have hX4 : X.card = 4 := by
    change (H \ H.filter (fun x => spokes G H x = 8)).card = 4
    rw [card_sdiff_of_subset (filter_subset _ _),h9,hH]
  have hType (p : Fin 67) (hp : p ∈ X) : (L p).card = 1 ∨ (L p).card = 2 := by
    have hPos : 0 < (L p).card := rank_twelve_no_p_nine_every_center_has_leaf ctx hH hAlpha hP h9 p hp
    obtain ⟨t,ht⟩ := card_pos.mp hPos
    obtain ⟨htH,ht8⟩ := mem_filter.mp (mem_filter.mp ht).1
    have htp := flipBare (mem_filter.mp ht).2
    obtain ⟨hpH,hpU⟩ := mem_sdiff.mp hp
    have hp8 : spokes G H p ≠ 8 := fun h => hpU (mem_filter.mpr ⟨hpH,h⟩)
    obtain ⟨K⟩ := NineMixedProbe.exists_probe ctx hH hAlpha hP h9 htH ht8 hpH hp8 htp.1
    have h := (K.leaf_count ctx hH hAlpha hP h9 htH ht8 hpH hp8 htp).2.1
    change (L p).card + (noPEightPairMembers G H).card / 2 + _ = 3 at h
    omega
  have hEach (p : Fin 67) (hp : p ∈ X) : (L p).card + (if p ∈ S then 1 else 0) = 2 := by
    rcases hType p hp with h | h
    · rw [if_pos (show p ∈ S from mem_filter.mpr ⟨hp,h⟩),h]
    · rw [if_neg (show p ∉ S from fun hm => by have hh := (mem_filter.mp hm).2; omega),h]
  have hSum := sum_congr (f := fun p => (L p).card + (if p ∈ S then 1 else 0)) (g := fun _ => 2) rfl hEach
  have hS : (∑ p ∈ X, if p ∈ S then (1 : ℕ) else 0) = S.card := by
    rw [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr (show S ⊆ X from filter_subset _ _)]
    rfl
  rw [sum_add_distrib,hS,sum_const,smul_eq_mul,hX4] at hSum
  have hPartition := no_p_eight_spoke_high_partition ctx hH hAlpha hP
  change (H.filter fun x => spokes G H x = 8).card =
    (∑ p ∈ X, (L p).card) + (noPEightPairMembers G H).card + _ at hPartition
  rw [h9,hM2] at hPartition
  exact ⟨hX4,hType,by omega⟩

#print axioms rank_twelve_no_p_nine_one_pair_leaf_counts

open Classical in
theorem NineMixedProbe.one_leaf_one_pair_label
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {t p : Fin 67}
    (K : NineMixedProbe G H t p) (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (h9 : (H.filter fun x => spokes G H x = 8).card = 9)
    (htH : t ∈ H) (ht8 : spokes G H t = 8) (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8) (htp : Bare G t p)
    (hp1 : (noPMixedLeaves G H p).card = 1) (hM2 : (noPEightPairMembers G H).card = 2) :
    spokes G H p = 7 ∧ bareDegree G p ≤ 9 := by
  obtain ⟨_,hCount,hDef⟩ := K.leaf_count ctx hH hAlpha hP h9 htH ht8 hpH hp8 htp
  let D := ((H.filter fun x => spokes G H x = 8) \ (noPMixedLeaves G H p ∪ noPEightPairMembers G H)) \ K.anchors
  change (noPMixedLeaves G H p).card + (noPEightPairMembers G H).card / 2 + D.card = 3 at hCount
  have hD : D.Nonempty := card_pos.mp (by omega)
  have hLo := hDef hD
  have hCaps := (K.exterior_grade_cap ctx hH hAlpha hP h9 hpH hp8).2
  omega

open Classical in
theorem NineMixedProbe.two_leaves_one_pair_omits_no_other_eight
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {t p : Fin 67}
    (K : NineMixedProbe G H t p) (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (h9 : (H.filter fun x => spokes G H x = 8).card = 9)
    (htH : t ∈ H) (ht8 : spokes G H t = 8) (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8) (htp : Bare G t p)
    (hp2 : (noPMixedLeaves G H p).card = 2) (hM2 : (noPEightPairMembers G H).card = 2) :
    H.filter (fun x => spokes G H x = 8) \ (noPMixedLeaves G H p ∪ noPEightPairMembers G H) ⊆ K.anchors := by
  intro x hx
  by_contra hn
  have h := (K.leaf_count ctx hH hAlpha hP h9 htH ht8 hpH hp8 htp).2.1
  let D := ((H.filter fun x => spokes G H x = 8) \ (noPMixedLeaves G H p ∪ noPEightPairMembers G H)) \ K.anchors
  change (noPMixedLeaves G H p).card + (noPEightPairMembers G H).card / 2 + D.card = 3 at h
  have hPos : 0 < D.card := card_pos.mpr ⟨x,mem_sdiff.mpr ⟨hx,hn⟩⟩
  omega

end Erdos151.Order67
