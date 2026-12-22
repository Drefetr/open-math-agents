import Order67ThirteenHighTwelveNoPMixedHighPartition
import Order67ThirteenHighTwelveNoPNineMixedLabels

/-! Selected isolated highs cost grade and omitted ones cost a crossing. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open ManyHigh (bare_row_cut)
open RankTwelveCrossing (flipBare)

open Classical in
theorem NineMixedProbe.isolate_count_le_one
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p : Fin 67}
    (K : NineMixedProbe G H u p) (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (h9 : (H.filter fun x => spokes G H x = 8).card = 9)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8) (hup : Bare G u p) :
    (noPEightIsolates G H).card ≤ 1 := by
  let U := H.filter fun x => spokes G H x = 8
  let I := noPEightIsolates G H
  let M := noPEightPairMembers G H
  let L := noPMixedLeaves G H p
  let D := (U \ (L ∪ M)) \ K.anchors
  let W := (K.anchors ∩ H).filter (fun x => spokes G H x = 8 ∧ bareDegree G x ≤ 8)
  have hIso (x : Fin 67) (hx : x ∈ I) : x ∈ U ∧ bareDegree G x = 8 ∧ x ∉ L ∪ M := by
    obtain ⟨hxU,hx0⟩ := mem_filter.mp hx
    obtain ⟨hxH,hx8⟩ := mem_filter.mp hxU
    have hNone (z : Fin 67) (hzH : z ∈ H) : ¬ Bare G x z := by
      intro h
      have hPos : 0 < bareContacts G H x := card_pos.mpr ⟨z,mem_filter.mpr ⟨hzH,h⟩⟩
      omega
    obtain ⟨hAdd,hEqual⟩ := bare_row_cut (G := G) (H := H) x
    refine ⟨hxU,by omega,?_⟩
    intro h
    rcases mem_union.mp h with hxL | hxM
    · exact hNone p hpH (flipBare (mem_filter.mp hxL).2)
    · obtain ⟨t,ht,hxt⟩ := no_p_eight_pair_has_mate hxM
      exact hNone t (mem_filter.mp (mem_filter.mp ht).1).1 hxt
  have hSel : I ∩ K.anchors ⊆ W := by
    intro x hx
    obtain ⟨hxI,hxJ⟩ := mem_inter.mp hx
    obtain ⟨hxU,hx8,_⟩ := hIso x hxI
    obtain ⟨hxH,hxC⟩ := mem_filter.mp hxU
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨hxJ,hxH⟩,hxC,hx8.le⟩
  have hOmit : I \ K.anchors ⊆ D := by
    intro x hx
    obtain ⟨hxI,hxJ⟩ := mem_sdiff.mp hx
    obtain ⟨hxU,_,hxElse⟩ := hIso x hxI
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hxU,hxElse⟩,hxJ⟩
  have hSelCap := (card_le_card hSel).trans (K.bare_edge_low_grade_eight_count ctx hH hAlpha hP h9 hpH hp8 hup)
  have hOmitCap := card_le_card hOmit
  have hI := card_sdiff_add_card_inter I K.anchors
  obtain ⟨hD1,_,hDef⟩ := K.leaf_count ctx hH hAlpha hP h9 huH hu8 hpH hp8 hup
  change D.card ≤ 1 at hD1
  change D.Nonempty → 7 ≤ spokes G H p at hDef
  have hSp := (K.exterior_grade_cap ctx hH hAlpha hP h9 hpH hp8).1
  have hBudget : D.card + (7 - spokes G H p) ≤ 1 := by
    by_cases h : D.Nonempty
    · have hp7 := hDef h
      omega
    · have hZ : D.card = 0 := by simpa using h
      omega
  change I.card ≤ 1
  omega

#print axioms NineMixedProbe.isolate_count_le_one

open Classical in
theorem no_p_eight_isolate_not_mixed_leaf_or_pair
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x p : Fin 67}
    (hx : x ∈ noPEightIsolates G H) (hp : p ∈ H) :
    x ∉ noPMixedLeaves G H p ∪ noPEightPairMembers G H := by
  have hZero := (mem_filter.mp hx).2
  have hNo (t : Fin 67) (ht : t ∈ H) : ¬ Bare G x t := by
    intro h
    have hP : 0 < bareContacts G H x := card_pos.mpr ⟨t,mem_filter.mpr ⟨ht,h⟩⟩
    omega
  intro h
  rcases mem_union.mp h with h | h
  · exact hNo p hp (flipBare (mem_filter.mp h).2)
  · obtain ⟨t,ht,hxt⟩ := no_p_eight_pair_has_mate h
    exact hNo t (mem_filter.mp (mem_filter.mp ht).1).1 hxt

open Classical in
theorem NineMixedProbe.exterior_type_of_selected_isolate
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p x : Fin 67}
    (K : NineMixedProbe G H u p) (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (h9 : (H.filter fun x => spokes G H x = 8).card = 9)
    (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8) (hup : Bare G u p)
    (hx : x ∈ noPEightIsolates G H) (hxJ : x ∈ K.anchors) :
    bareDegree G p = 10 ∧ spokes G H p = 6 := by
  obtain ⟨hxU,hx0⟩ := mem_filter.mp hx
  obtain ⟨hxH,hx8⟩ := mem_filter.mp hxU
  obtain ⟨hAdd,hEq⟩ := bare_row_cut (G := G) (H := H) x
  obtain ⟨hLo,hHi,hC⟩ := K.exterior_grade_cap ctx hH hAlpha hP h9 hpH hp8
  have hR := K.bare_edge_selected_pair_grade ctx hH hAlpha hP h9 hpH hp8 hup
    (mem_inter.mpr ⟨hxJ,hxH⟩) (fun h => hp8 (h ▸ hx8))
  omega

#print axioms NineMixedProbe.exterior_type_of_selected_isolate
end Erdos151.Order67
