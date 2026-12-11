import Order67ThirteenHighTwelveNoPNineMixedActive
import Order67ThirteenHighTwelveNoPNineFourStarsImpossible

/-! With no pairs and one isolate, all four centers must be double stars. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open ManyHigh (bare_row_cut)
open RankTwelveCrossing (flipBare)

open Classical in
private theorem no_p_nine_four_double_leaf_counts
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h9 : (H.filter fun x => spokes G H x = 8).card = 9)
    (hM0 : (noPEightPairMembers G H).card = 0) (hI1 : (noPEightIsolates G H).card = 1) :
    let X := H \ H.filter (fun x => spokes G H x = 8)
    X.card = 4 ∧ ∀ q ∈ X, (noPMixedLeaves G H q).card = 2 := by
  intro X
  let L := noPMixedLeaves G H
  have hX4 : X.card = 4 := by
    change (H \ H.filter (fun x => spokes G H x = 8)).card = 4
    rw [card_sdiff_of_subset (filter_subset _ _),h9,hH]
  refine ⟨hX4,?_⟩
  have hMin (q : Fin 67) (hq : q ∈ X) : 2 ≤ (L q).card := by
    have hPos : 0 < (L q).card := rank_twelve_no_p_nine_every_center_has_leaf ctx hH hAlpha hP h9 q hq
    have hq8 : spokes G H q ≠ 8 := fun h => (mem_sdiff.mp hq).2 (mem_filter.mpr ⟨(mem_sdiff.mp hq).1,h⟩)
    obtain ⟨t,ht⟩ := card_pos.mp hPos
    obtain ⟨htH,ht8⟩ := mem_filter.mp (mem_filter.mp ht).1
    have htq := flipBare (mem_filter.mp ht).2
    have hqH := (mem_sdiff.mp hq).1
    obtain ⟨K⟩ := NineMixedProbe.exists_probe ctx hH hAlpha hP h9 htH ht8 hqH hq8 htq.1
    obtain ⟨hD1,hEq,_⟩ := K.leaf_count ctx hH hAlpha hP h9 htH ht8 hqH hq8 htq
    change (L q).card + (noPEightPairMembers G H).card / 2 + _ = 3 at hEq
    omega
  have hTotal := no_p_eight_spoke_high_partition ctx hH hAlpha hP
  change (H.filter fun x => spokes G H x = 8).card = (∑ q ∈ X, (L q).card) + _ + _ at hTotal
  rw [h9,hM0,hI1] at hTotal
  have hEqual : (∑ q ∈ X, (2 : ℕ)) = ∑ q ∈ X, (L q).card := by
    rw [sum_const,smul_eq_mul,hX4]
    omega
  exact fun q hq => ((sum_eq_sum_iff_of_le hMin).mp hEqual q hq).symm

open Classical in
theorem rank_twelve_no_p_nine_zero_pairs_one_isolate_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h9 : (H.filter fun x => spokes G H x = 8).card = 9)
    (hM0 : (noPEightPairMembers G H).card = 0) (hI1 : (noPEightIsolates G H).card = 1) : False := by
  let U := H.filter fun x => spokes G H x = 8
  let X := H \ U
  let M := noPEightPairMembers G H
  let L := noPMixedLeaves G H
  let I := noPEightIsolates G H
  obtain ⟨hX4,hLC⟩ := no_p_nine_four_double_leaf_counts ctx hH hAlpha hP h9 hM0 hI1
  change X.card = 4 at hX4
  change ∀ q ∈ X, (L q).card = 2 at hLC
  change M.card = 0 at hM0
  obtain ⟨x,hx⟩ := card_pos.mp (by rw [show I.card = 1 from hI1]; decide : 0 < I.card)
  obtain ⟨hxU,hx0⟩ := mem_filter.mp hx
  obtain ⟨hxH,hx8⟩ := mem_filter.mp hxU
  have hNoX (q : Fin 67) (hq : q ∈ H) : x ∉ L q := by
    intro h
    have hPos : 0 < bareContacts G H x := card_pos.mpr ⟨q,mem_filter.mpr ⟨hq,flipBare (mem_filter.mp h).2⟩⟩
    omega
  apply rank_twelve_four_double_stars_impossible ctx hH hAlpha hP (X := X) (fun _ h => h) hX4 hLC
  intro q hq t ht
  obtain ⟨htH,ht8⟩ := mem_filter.mp (mem_filter.mp ht).1
  have htq := flipBare (mem_filter.mp ht).2
  have hqH := (mem_sdiff.mp hq).1
  have hq8 : spokes G H q ≠ 8 := fun h => (mem_sdiff.mp hq).2 (mem_filter.mpr ⟨hqH,h⟩)
  obtain ⟨K⟩ := NineMixedProbe.exists_probe ctx hH hAlpha hP h9 htH ht8 hqH hq8 htq.1
  obtain ⟨_,hEq,hDef⟩ := K.leaf_count ctx hH hAlpha hP h9 htH ht8 hqH hq8 htq
  let D := (U \ (L q ∪ M)) \ K.anchors
  change (L q).card + M.card / 2 + D.card = 3 at hEq
  have hD1 : D.card = 1 := by have h := hLC q hq; omega
  have hqLo := hDef (card_pos.mp (by rw [hD1]; decide : 0 < D.card))
  obtain ⟨_,hqHi,hqCap⟩ := K.exterior_grade_cap ctx hH hAlpha hP h9 hqH hq8
  have hq7 : spokes G H q = 7 := by omega
  have hxJ : x ∉ K.anchors := by
    intro hJ
    have h := K.bare_edge_selected_pair_grade ctx hH hAlpha hP h9 hqH hq8 htq (mem_inter.mpr ⟨hJ,hxH⟩)
      (fun h => hq8 (h ▸ hx8))
    obtain ⟨ha,he⟩ := bare_row_cut (G := G) (H := H) x
    omega
  have hNoM (y : Fin 67) : y ∉ M := fun h => by have hPos : 0 < M.card := card_pos.mpr ⟨y,h⟩; omega
  have hxD : x ∈ D := mem_sdiff.mpr
    ⟨mem_sdiff.mpr ⟨hxU,fun h => (mem_union.mp h).elim (hNoX q hqH) (hNoM x)⟩,hxJ⟩
  have hSingle : D = {x} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hxD) (by rw [hD1,card_singleton])).symm
  refine ⟨K.anchors,K.indep,?_,K.retained,?_⟩
  · intro y hy
    obtain ⟨r,hr,hyr⟩ := mem_biUnion.mp hy
    by_contra hyJ
    have hrH := (mem_sdiff.mp (mem_of_mem_erase hr)).1
    have hYQ : y ∉ L q := fun h => Finset.disjoint_left.mp
      (no_p_mixed_leaves_disjoint ctx hH hAlpha hP hrH hqH (mem_erase.mp hr).1) hyr h
    have hyD : y ∈ D := mem_sdiff.mpr
      ⟨mem_sdiff.mpr ⟨(mem_filter.mp hyr).1,fun h => (mem_union.mp h).elim hYQ (hNoM y)⟩,hyJ⟩
    exact hNoX r hrH (mem_singleton.mp (hSingle ▸ hyD) ▸ hyr)
  · intro l hl
    by_cases hJ : l ∈ K.anchors
    · have hEmpty : K.anchors.filter (Bare G l) = ∅ := filter_eq_empty_iff.mpr
        (fun y hy hly => K.indep hJ hy hly.1.ne hly.1)
      change (K.anchors.filter (Bare G l)).card ≤ 2
      rw [hEmpty,card_empty]
      decide
    · have h := (K.bare_edge_raw_caps ctx hH hAlpha hP h9 hqH hq8 htq).2.2.2 l hJ (fun h => hl (h.symm ▸ htH))
      simpa [hq7] using h

#print axioms rank_twelve_no_p_nine_zero_pairs_one_isolate_impossible
end Erdos151.Order67
