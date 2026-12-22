import Order67ThirteenHighTwelveNoPSevenMixedProbe
import Order67ThirteenHighTwelveNoPLargeGradeCaps
import Order67ThirteenHighTwelveNoPMixedLeafSets

/-! A large-grade exterior high forces a local deficit in the seven-mark cone. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs omitted_of_positive_low_contacts)
open RankTwelveCrossing (flipBare)

open Classical in
private theorem seven_mark_high_grade_leaves
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h7 : (H.filter fun x => spokes G H x = 8).card = 7)
    (hpH : p ∈ H) (hp11 : 11 ≤ bareDegree G p) : spokes G H p ≤ 5 ∧ 1 ≤ (noPMixedLeaves G H p).card ∧
      bareDegree G p ≤ spokes G H p + 5 + (noPMixedLeaves G H p).card := by
  let U := H.filter fun x => spokes G H x = 8
  let X := H \ U
  let L := noPMixedLeaves G H p
  have hpB : bareDegree G p ≤ 12 := (bare_degree_le_independence_number G p).trans hAlpha.le
  have hpSp := ctx.spokesCap p hpH
  have hpEnv := rank_twelve_no_p_high_grade_cap ctx hH hAlpha hP hpH
  have hp12 (h : bareDegree G p = 12) : spokes G H p ≤ 4 :=
    rank_twelve_no_p_degree_twelve_spokes_le_four ctx hH hAlpha hP hpH h
  have hpNo7 (h : bareDegree G p = 11) : spokes G H p ≠ 7 := rank_twelve_seven_eleven_impossible ctx hH hAlpha hpH h
  have hpNo6 (h : bareDegree G p = 11) : spokes G H p ≠ 6 :=
    rank_twelve_no_p_large_excludes_eleven_six ctx hH hAlpha hP h7.ge hpH h
  have hpLoSp : spokes G H p ≤ 5 := by omega
  have hpX : p ∈ X := mem_sdiff.mpr ⟨hpH,fun h => by have hh := (mem_filter.mp h).2; omega⟩
  have hX6 : X.card = 6 := by
    change (H \ U).card = 6
    rw [card_sdiff_of_subset (show U ⊆ H from filter_subset _ _),show U.card = 7 from h7,hH]
  have hXcap : bareContacts G X p ≤ 5 := by
    have hSub : X.filter (Bare G p) ⊆ X.erase p := fun x hx =>
      mem_erase.mpr ⟨(mem_filter.mp hx).2.1.ne.symm,(mem_filter.mp hx).1⟩
    have h := card_le_card hSub
    rw [card_erase_of_mem hpX,hX6] at h
    exact h
  have hPart := bareContacts_partition (G := G) (I := H) (H := U) p
  rw [inter_eq_right.mpr (show U ⊆ H from filter_subset _ _)] at hPart
  change bareContacts G X p + L.card = bareContacts G H p at hPart
  obtain ⟨hAdd,hEq⟩ := bare_row_cut (G := G) (H := H) p
  exact ⟨hpLoSp,show 1 ≤ L.card from by omega,show bareDegree G p ≤ spokes G H p + 5 + L.card from by omega⟩

open Classical in
private theorem seven_mark_high_grade_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h7 : (H.filter fun x => spokes G H x = 8).card = 7)
    (hpH : p ∈ H) (hp11 : 11 ≤ bareDegree G p) :
    bareDegree G p = 11 ∧ spokes G H p = 5 ∧ (noPMixedLeaves G H p).card = 1 := by
  let U := H.filter fun x => spokes G H x = 8
  let L := noPMixedLeaves G H p
  obtain ⟨hpLoSp,hLge,hRow⟩ := seven_mark_high_grade_leaves ctx hH hAlpha hP h7 hpH hp11
  change 1 ≤ L.card at hLge
  obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0 < L.card)
  obtain ⟨huH,hu8⟩ := mem_filter.mp (mem_filter.mp hu).1
  have hup := flipBare (mem_filter.mp hu).2
  obtain ⟨K⟩ := SevenMixedProbe.exists_probe ctx hH hAlpha hP h7 huH hu8 hpH (by omega) hup.1
  have hpB := (bare_degree_le_independence_number G p).trans hAlpha.le
  have hKUp : (K.anchors ∩ U).card ≤ 6 := K.count_upper
  have hBu := K.budget
  dsimp only at hBu
  change 9 + _ + _ + _ ≤ 2 * (K.anchors ∩ U).card at hBu
  have hpDef := single_le_sum (s := K.anchors ∩ H) (f := fun x => 7 - spokes G H x) (fun _ _ => Nat.zero_le _)
    (mem_inter.mpr ⟨K.center_selected,hpH⟩)
  have hK6 : (K.anchors ∩ U).card = 6 := by omega
  have hDisj : Disjoint L (K.anchors ∩ U) := Finset.disjoint_left.mpr (fun x hx hy =>
    K.indep K.center_selected (mem_inter.mp hy).1 (mem_filter.mp hx).2.1.ne (mem_filter.mp hx).2.1)
  have hCard := card_le_card (union_subset (show L ⊆ U from filter_subset _ _) (show K.anchors ∩ U ⊆ U from inter_subset_right))
  rw [card_union_of_disjoint hDisj,hK6,show U.card = 7 from h7] at hCard
  change bareDegree G p ≤ spokes G H p + 5 + L.card at hRow
  exact ⟨by omega,by omega,show L.card = 1 from by omega⟩

open Classical in
theorem rank_twelve_no_p_seven_mark_grade_le_ten
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h7 : (H.filter fun x => spokes G H x = 8).card = 7)
    (hpH : p ∈ H) : bareDegree G p ≤ 10 := by
  by_contra! hn
  let U := H.filter fun x => spokes G H x = 8
  obtain ⟨hp11,hp5,hL⟩ := seven_mark_high_grade_profile ctx hH hAlpha hP h7 hpH (by omega)
  obtain ⟨J,m,hJ,hLocal,hChain,hSize,_,hRet,_⟩ := rank_twelve_bare_row_local_successor_profile (H := H) p
  have hJMax := hJ.card_le_indepNum.trans_eq hAlpha
  have hpOutside : p ∉ J := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) p)
  have hStart : bareRow G p ∩ U = noPMixedLeaves G H p := by
    ext x
    simp only [bareRow,mem_inter,mem_filter,mem_univ,true_and,noPMixedLeaves,U]
    tauto
  have hK := enlargement_chain_high_count (H := U) hChain
  rw [hStart,hL] at hK
  have hBudget (floor : ℕ) (hF : floor ≤ effective G J) :=
    rank_twelve_no_p_marked_crossing_budget ctx hH hAlpha hP hJ hpH hpOutside hF
  have hM : m = 0 ∨ m = 1 := by omega
  rcases hM with hm | hm
  · have hJ11 : J.card = 11 := by omega
    have hF := effective_floor_at_local_eleven ctx.fourFree ctx.no14 hJ hLocal hJ11
    have h := hBudget 74 hF
    change 74 + U.card + bareContacts G (J \ H) p + _ + _ + _ ≤ 5 * J.card + 26 + _ + 2 * (J ∩ U).card at h
    rw [show U.card = 7 from h7,hJ11,if_neg (by omega : spokes G H p ≠ 8)] at h
    omega
  · have hJ12 : J.card = 12 := by omega
    have hF := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hJ hLocal hJ12
    have h := hBudget 84 hF
    change 84 + U.card + bareContacts G (J \ H) p + _ + _ + _ ≤ 5 * J.card + 26 + _ + 2 * (J ∩ U).card at h
    rw [show U.card = 7 from h7,hJ12,if_neg (by omega : spokes G H p ≠ 8)] at h
    omega

#print axioms rank_twelve_no_p_seven_mark_grade_le_ten
end Erdos151.Order67
