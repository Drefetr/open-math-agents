import Order67ThirteenHighTwelveNoPNineMixedTriangleCover
import Order67ThirteenHighTwelveNoPNineFourStarsImpossible

/-! Outside the original two rows, an exterior center has at most one exterior bare neighbor. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open ManyHigh (bare_row_cut)
open RankTwelveCrossing (flipBare)

open Classical in
private theorem exterior_grade_of_double_leaves
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {q p w : Fin 67}
    (hH : H.card = 13) (h9 : (H.filter fun x => spokes G H x = 8).card = 9)
    (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8) (hwH : w ∈ H) (hw8 : spokes G H w ≠ 8)
    (hqH : q ∈ H) (hq8 : spokes G H q ≠ 8) (hpw : p ≠ w) (hqp : q ≠ p) (hqw : q ≠ w)
    (hRowP : H.filter (Bare G p) = noPMixedLeaves G H p)
    (hRowW : H.filter (Bare G w) = noPMixedLeaves G H w)
    (hL2 : (noPMixedLeaves G H q).card = 2) (hqSp : spokes G H q ≤ 6) : bareDegree G q ≤ 9 := by
  let U := H.filter fun x => spokes G H x = 8
  let X := H \ U
  have hX4 : X.card = 4 := by
    change (H \ U).card = 4
    rw [card_sdiff_of_subset (show U ⊆ H from filter_subset _ _),show U.card = 9 from h9,hH]
  have hIn {t : Fin 67} (htH : t ∈ H) (ht8 : spokes G H t ≠ 8) : t ∈ X :=
    mem_sdiff.mpr ⟨htH,fun h => ht8 (mem_filter.mp h).2⟩
  have hpX := hIn hpH hp8
  have hwX := hIn hwH hw8
  have hqX := hIn hqH hq8
  have noEdge (t : Fin 67) (htRow : H.filter (Bare G t) = noPMixedLeaves G H t) (h : Bare G q t) : False := by
    have hqIn : q ∈ H.filter (Bare G t) := mem_filter.mpr ⟨hqH,flipBare h⟩
    exact (mem_sdiff.mp hqX).2 (mem_filter.mp (htRow ▸ hqIn)).1
  have hSub : X.filter (Bare G q) ⊆ ((X.erase p).erase w).erase q := by
    intro t ht
    obtain ⟨htX,hqt⟩ := mem_filter.mp ht
    exact mem_erase.mpr ⟨hqt.1.ne.symm,mem_erase.mpr
      ⟨fun h => noEdge w hRowW (h ▸ hqt),mem_erase.mpr ⟨fun h => noEdge p hRowP (h ▸ hqt),htX⟩⟩⟩
  have hC := card_le_card hSub
  rw [card_erase_of_mem (mem_erase.mpr ⟨hqw,mem_erase.mpr ⟨hqp,hqX⟩⟩),
    card_erase_of_mem (mem_erase.mpr ⟨hpw.symm,hwX⟩),card_erase_of_mem hpX,hX4] at hC
  change bareContacts G X q ≤ 1 at hC
  have hPart := bareContacts_partition (G := G) (I := H) (H := U) q
  rw [inter_eq_right.mpr (show U ⊆ H from filter_subset _ _)] at hPart
  change bareContacts G X q + bareContacts G U q = bareContacts G H q at hPart
  change bareContacts G U q = 2 at hL2
  obtain ⟨hAdd,hEq⟩ := bare_row_cut (G := G) (H := H) q
  omega

open Classical in
theorem rank_twelve_no_p_nine_two_exterior_triangle_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p w : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h9 : (H.filter fun x => spokes G H x = 8).card = 9)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8)
    (hwH : w ∈ H) (hw8 : spokes G H w ≠ 8) (hup : G.Adj u p) (huw : G.Adj u w) (hpw : G.Adj p w) : False := by
  let U := H.filter fun x => spokes G H x = 8
  let X := H \ U
  let L := noPMixedLeaves G H
  obtain ⟨hpRow,hwRow,hp9,hw9,_,_⟩ := rank_twelve_no_p_nine_two_exterior_triangle_rows ctx hH hAlpha hP h9
    huH hu8 hpH hp8 hwH hw8 hup huw hpw
  obtain ⟨hLeaves,hCover⟩ := rank_twelve_no_p_nine_two_exterior_triangle_leaf_cover ctx hH hAlpha hP h9
    huH hu8 hpH hp8 hwH hw8 hup huw hpw
  change (∀ q ∈ X, (L q).card = 2) at hLeaves
  change X.biUnion L = U.erase u at hCover
  have hX4 : X.card = 4 := by
    change (H \ U).card = 4
    rw [card_sdiff_of_subset (show U ⊆ H from filter_subset _ _),show U.card = 9 from h9,hH]
  have hZero := rank_twelve_no_p_eight_spoke_nonbare_has_no_bare_high ctx hH hAlpha hP huH hu8 hpH hup
    (fun h => h.2 ⟨w,huw.symm,hpw.symm⟩)
  have huB : bareDegree G u = 8 := by
    obtain ⟨hAdd,hEq⟩ := bare_row_cut (G := G) (H := H) u
    omega
  have hDisj : (X : Set (Fin 67)).PairwiseDisjoint L :=
    fun _ ha _ hb h => no_p_mixed_leaves_disjoint ctx hH hAlpha hP (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1 h
  apply rank_twelve_four_double_stars_impossible ctx hH hAlpha hP (X := X) (fun _ h => h) hX4 hLeaves
  intro q hq t ht
  obtain ⟨hqH,hqU⟩ := mem_sdiff.mp hq
  have hq8 : spokes G H q ≠ 8 := fun h => hqU (mem_filter.mpr ⟨hqH,h⟩)
  obtain ⟨htH,ht8⟩ := mem_filter.mp (mem_filter.mp ht).1
  have htq := flipBare (mem_filter.mp ht).2
  obtain ⟨K⟩ := NineMixedProbe.exists_probe ctx hH hAlpha hP h9 htH ht8 hqH hq8 htq.1
  obtain ⟨_,hqSp,hqCap⟩ := K.exterior_grade_cap ctx hH hAlpha hP h9 hqH hq8
  have hq9 : bareDegree G q ≤ 9 := by
    by_cases h7 : spokes G H q = 7
    · omega
    · by_cases hqp : q = p
      · exact hqp.symm ▸ hp9.le
      · by_cases hqw : q = w
        · exact hqw.symm ▸ hw9.le
        · exact exterior_grade_of_double_leaves hH h9 hpH hp8 hwH hw8 hqH hq8 hpw.ne hqp hqw hpRow hwRow
            (hLeaves q hq) (by omega)
  have huO : u ∉ K.anchors := by
    intro huJ
    have huS : u ∈ K.anchors ∩ H := mem_inter.mpr ⟨huJ,huH⟩
    have hh := K.bare_edge_selected_pair_grade ctx hH hAlpha hP h9 hqH hq8 htq huS
      (fun he => hq8 (he ▸ hu8))
    omega
  have huNe : u ≠ t := fun he => by
    have hPos : 0 < bareContacts G H u := card_pos.mpr ⟨q,mem_filter.mpr ⟨hqH,he.symm ▸ htq⟩⟩
    omega
  have huCut : u ∈ (H \ K.anchors).erase t := mem_erase.mpr ⟨huNe,mem_sdiff.mpr ⟨huH,huO⟩⟩
  have hq7 : spokes G H q = 7 := by
    have h := (K.shortage_consumes_budget huCut (K.zero_high_contacts_short hZero)).1
    omega
  have hSub : K.anchors ∩ U ⊆ (X.erase q).biUnion L := by
    intro x hx
    obtain ⟨hxJ,hxU⟩ := mem_inter.mp hx
    have hxR : x ∈ U.erase u := mem_erase.mpr ⟨fun h => huO (h ▸ hxJ),hxU⟩
    obtain ⟨r,hr,hxr⟩ := mem_biUnion.mp (hCover.symm ▸ hxR)
    have hrq : r ≠ q := fun h => by
      have hqx : Bare G q x := (mem_filter.mp (h ▸ hxr : x ∈ L q)).2
      exact K.indep K.exterior_selected hxJ hqx.1.ne hqx.1
    exact mem_biUnion.mpr ⟨r,mem_erase.mpr ⟨hrq,hr⟩,hxr⟩
  have hBack : (X.erase q).biUnion L ⊆ K.anchors ∩ U := by
    apply (eq_of_subset_of_card_le hSub ?_).symm.subset
    have hD : (↑(X.erase q) : Set (Fin 67)).PairwiseDisjoint L :=
      fun _ ha _ hb h => hDisj (mem_of_mem_erase ha) (mem_of_mem_erase hb) h
    rw [card_biUnion hD,sum_congr rfl (fun r hr => hLeaves r (mem_of_mem_erase hr)),
      sum_const,smul_eq_mul,card_erase_of_mem hq,hX4,show (K.anchors ∩ U).card = 6 from K.selected_eight]
  refine ⟨K.anchors,K.indep,hBack.trans inter_subset_left,K.retained,?_⟩
  intro l hl
  by_cases hlJ : l ∈ K.anchors
  · have hEmpty : K.anchors.filter (Bare G l) = ∅ := filter_eq_empty_iff.mpr
      (fun y hy hly => K.indep hlJ hy hly.1.ne hly.1)
    change (K.anchors.filter (Bare G l)).card ≤ 2
    rw [hEmpty,card_empty]
    decide
  · have hLow := (K.bare_edge_raw_caps ctx hH hAlpha hP h9 hqH hq8 htq).2.2.2 l hlJ (fun h => hl (h.symm ▸ htH))
    simpa [hq7] using hLow

#print axioms rank_twelve_no_p_nine_two_exterior_triangle_impossible
end Erdos151.Order67
