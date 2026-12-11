import Order67ThirteenHighTwelveNoPNineMixedTriangleExterior
import Order67ThirteenHighTwelveNoPMixedLeafSets

/-! An exterior mixed triangle leaves one eight-spoke high outside four double leaf rows. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open ManyHigh (bare_row_cut)
open RankTwelveCrossing (flipBare)

open Classical in
theorem rank_twelve_no_p_nine_two_exterior_triangle_leaf_cover
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p w : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h9 : (H.filter fun x => spokes G H x = 8).card = 9)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8)
    (hwH : w ∈ H) (hw8 : spokes G H w ≠ 8) (hup : G.Adj u p) (huw : G.Adj u w) (hpw : G.Adj p w) :
    let U := H.filter fun x => spokes G H x = 8
    let X := H \ U
    (∀ q ∈ X, (noPMixedLeaves G H q).card = 2) ∧ X.biUnion (noPMixedLeaves G H) = U.erase u := by
  intro U X
  obtain ⟨hpRow,_,hp9,_,hp7,_⟩ := rank_twelve_no_p_nine_two_exterior_triangle_rows ctx hH hAlpha hP h9
    huH hu8 hpH hp8 hwH hw8 hup huw hpw
  have hpTwo : (noPMixedLeaves G H p).card = 2 := by
    obtain ⟨hAdd,hEq⟩ := bare_row_cut (G := G) (H := H) p
    change H.filter (Bare G p) = noPMixedLeaves G H p at hpRow
    have hC := congrArg Finset.card hpRow
    change bareContacts G H p = (noPMixedLeaves G H p).card at hC
    omega
  obtain ⟨t,ht⟩ := card_pos.mp (by rw [hpTwo]; decide : 0 < (noPMixedLeaves G H p).card)
  obtain ⟨htH,ht8⟩ := mem_filter.mp (mem_filter.mp ht).1
  have htp := flipBare (mem_filter.mp ht).2
  have hZero := rank_twelve_no_p_eight_spoke_nonbare_has_no_bare_high ctx hH hAlpha hP huH hu8 hpH hup
    (fun h => h.2 ⟨w,huw.symm,hpw.symm⟩)
  have huNot (q : Fin 67) (hq : q ∈ H) : u ∉ noPMixedLeaves G H q := by
    intro huQ
    have hPos : 0 < bareContacts G H u := card_pos.mpr ⟨q,mem_filter.mpr ⟨hq,flipBare (mem_filter.mp huQ).2⟩⟩
    omega
  obtain ⟨K⟩ := NineMixedProbe.exists_probe ctx hH hAlpha hP h9 htH ht8 hpH hp8 htp.1
  have huT : u ≠ t := fun h => huNot p hpH (h.symm ▸ ht)
  have huO := K.omitted_column_of_adjacent_exterior huH huT hup
  have ⟨_,_,hFull⟩ := K.shortage_consumes_budget huO (K.zero_high_contacts_short hZero)
  have hMin (q : Fin 67) (hq : q ∈ X) : 2 ≤ (noPMixedLeaves G H q).card := by
    by_cases he : q = p
    · exact he.symm ▸ hpTwo.ge
    · obtain ⟨hqH,hqU⟩ := mem_sdiff.mp hq
      have hq8 : spokes G H q ≠ 8 := fun h => hqU (mem_filter.mpr ⟨hqH,h⟩)
      have hqO : q ∈ (H \ K.anchors).erase t := mem_erase.mpr
        ⟨fun h => hq8 (h.symm ▸ ht8),mem_sdiff.mpr ⟨hqH,K.other_exterior_omitted hqH hq8 he⟩⟩
      have hqFull := hFull q hqO (fun h => hq8 (h.symm ▸ hu8))
      simp only [nineMixedShortage,if_neg hq8] at hqFull
      have hNoPQ : ¬ Bare G q p := by
        intro h
        have hqRow : q ∈ H.filter (Bare G p) := mem_filter.mpr ⟨hqH,flipBare h⟩
        exact hqU (mem_filter.mp (hpRow ▸ hqRow)).1
      exact K.exterior_has_leaves_of_crossings (by omega) hNoPQ
  have hU9 : U.card = 9 := h9
  have hX4 : X.card = 4 := by
    change (H \ U).card = 4
    rw [card_sdiff_of_subset (show U ⊆ H from filter_subset _ _),hU9,hH]
  have huU : u ∈ U := mem_filter.mpr ⟨huH,hu8⟩
  have hU8 : (U.erase u).card = 8 := by rw [card_erase_of_mem huU,hU9]
  have hSub : X.biUnion (noPMixedLeaves G H) ⊆ U.erase u := by
    intro y hy
    obtain ⟨q,hq,hy⟩ := mem_biUnion.mp hy
    exact mem_erase.mpr ⟨fun h => huNot q (mem_sdiff.mp hq).1 (h ▸ hy),(mem_filter.mp hy).1⟩
  have hDisj : (X : Set (Fin 67)).PairwiseDisjoint (noPMixedLeaves G H) :=
    fun _ hp _ hq h => no_p_mixed_leaves_disjoint ctx hH hAlpha hP (mem_sdiff.mp hp).1 (mem_sdiff.mp hq).1 h
  have hSumCap := card_le_card hSub
  rw [card_biUnion hDisj,hU8] at hSumCap
  have hSumMin := sum_le_sum (s := X) (f := fun _ => 2) hMin
  rw [sum_const,smul_eq_mul,hX4] at hSumMin
  have hSum : (∑ q ∈ X, (noPMixedLeaves G H q).card) = ∑ _q ∈ X, (2 : ℕ) := by
    rw [sum_const,smul_eq_mul,hX4]
    omega
  have hEach := (sum_eq_sum_iff_of_le hMin).mp hSum.symm
  refine ⟨fun q hq => (hEach q hq).symm,?_⟩
  apply eq_of_subset_of_card_le hSub
  rw [card_biUnion hDisj,hU8]
  omega

#print axioms rank_twelve_no_p_nine_two_exterior_triangle_leaf_cover
end Erdos151.Order67
