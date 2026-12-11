import Order67ThirteenHighTwelveNoPEightMixedFiveCompanion

/-! Selected center shortages and omitted exterior columns share the same budget. -/
namespace Erdos151.Order67.EightMixedProbe

open Finset SimpleGraph
open ElevenHighThirteen (spokes)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p : Fin 67}

open Classical in
theorem mark_count (K : EightMixedProbe G H u p) :
    let U := H.filter fun x => spokes G H x = 8
    (K.anchors ∩ U).card = 5 ∨ (K.anchors ∩ U).card = 6 := by
  intro U
  have h := K.budget
  dsimp only at h
  change 10 + _ + _ + _ ≤ 2 * (K.anchors ∩ U).card at h
  have hCap : (K.anchors ∩ U).card ≤ 6 := K.count_upper
  omega

open Classical in
theorem six_exterior_single (K : EightMixedProbe G H u p) (hH : H.card = 13)
    (h8 : (H.filter fun x => spokes G H x = 8).card = 8)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8)
    (hSix : (K.anchors ∩ H.filter (fun x => spokes G H x = 8)).card = 6) :
    let X := H \ H.filter fun x => spokes G H x = 8
    K.anchors ∩ X = {p} := by
  intro X
  have hpX : p ∈ X := mem_sdiff.mpr ⟨hpH,fun h => hp8 (mem_filter.mp h).2⟩
  have h := (K.exterior_crossing_lower hH h8 huH hu8).1
  rw [hSix] at h
  change (K.anchors ∩ X).card + 6 = 7 at h
  symm
  apply eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨K.center_selected,hpX⟩))
  rw [card_singleton]
  omega

open Classical in
theorem exterior_column_split (K : EightMixedProbe G H u p) (y : Fin 67) :
    let X := H \ H.filter fun x => spokes G H x = 8
    bareContacts G (K.anchors ∩ H) y =
      (K.anchors ∩ noPMixedLeaves G H y).card + bareContacts G (K.anchors ∩ X) y := by
  intro X
  let U := H.filter fun x => spokes G H x = 8
  let S := K.anchors ∩ H
  have h := bareContacts_partition (G := G) (I := S) (H := U) y
  have hA : S \ U = K.anchors ∩ X := by
    ext z
    simp only [S,X,U,mem_sdiff,mem_inter,and_assoc]
  have hB : (S ∩ U).filter (Bare G y) = K.anchors ∩ noPMixedLeaves G H y := by
    ext z
    simp only [S,noPMixedLeaves,mem_filter,mem_inter]
    constructor
    · rintro ⟨⟨⟨hJ,_⟩,hU⟩,hy⟩
      exact ⟨hJ,mem_filter.mp hU,hy⟩
    · rintro ⟨hJ,hU,hy⟩
      exact ⟨⟨⟨hJ,hU.1⟩,mem_filter.mpr hU⟩,hy⟩
  rw [hA] at h
  change _ + ((S ∩ U).filter (Bare G y)).card = _ at h
  rw [hB,add_comm] at h
  exact h.symm

open Classical in
theorem exterior_deficiency_bound (K : EightMixedProbe G H u p) (hpH : p ∈ H)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) :
    let X := H \ H.filter fun x => spokes G H x = 8
    (7 - spokes G H p) + (∑ y ∈ X \ K.anchors, (2 - bareContacts G (K.anchors ∩ H) y)) ≤ 2 := by
  intro X
  let U := H.filter fun x => spokes G H x = 8
  let J := K.anchors
  let S := J ∩ H
  let Y := X \ J
  let O := (H \ J).erase u
  let q (y : Fin 67) := 2 - bareContacts G S y - (if y ∈ U then 1 else 0)
  have huU : u ∈ U := mem_filter.mpr ⟨huH,hu8⟩
  have hYO : Y ⊆ O := by
    intro y hy
    obtain ⟨hyX,hyJ⟩ := mem_sdiff.mp hy
    obtain ⟨hyH,hyU⟩ := mem_sdiff.mp hyX
    exact mem_erase.mpr ⟨fun h => hyU (h.symm ▸ huU),mem_sdiff.mpr ⟨hyH,hyJ⟩⟩
  have hQty := sum_le_sum_of_subset_of_nonneg (f := q) hYO (fun _ _ _ => Nat.zero_le _)
  have h := K.budget
  dsimp only at h
  change 10 + (∑ x ∈ S, (7 - spokes G H x)) + _ + (∑ y ∈ O, q y) ≤ 2 * (J ∩ U).card at h
  have hK : (J ∩ U).card ≤ 6 := K.count_upper
  have hSp := single_le_sum (s := S) (f := fun x => 7 - spokes G H x) (fun _ _ => Nat.zero_le _)
    (mem_inter.mpr ⟨K.center_selected,hpH⟩)
  have hq : (∑ y ∈ Y, q y) = ∑ y ∈ Y, (2 - bareContacts G S y) := by
    apply sum_congr rfl
    intro y hy
    have hyU : y ∉ U := (mem_sdiff.mp (mem_sdiff.mp hy).1).2
    simp only [q,if_neg hyU,Nat.sub_zero]
  change (7 - spokes G H p) + (∑ y ∈ Y, (2 - bareContacts G S y)) ≤ 2
  rw [← hq]
  omega

#print axioms mark_count
#print axioms six_exterior_single
#print axioms exterior_column_split
#print axioms exterior_deficiency_bound
end Erdos151.Order67.EightMixedProbe
