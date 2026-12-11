import Order67ThirteenHighTwelveNoPEightMixedDoubleSix
import Order67ThirteenHighTwelveNoPNineFourStarsImpossible

/-! An inactive center consumes a deficit, and a grade-ten double spends its extra excess at a high. -/
namespace Erdos151.Order67.EightMixedProbe

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)

open Classical in
theorem four_stars_no_low_excess {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p z : Fin 67}
    (K : EightMixedProbe G H u p) (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (h8 : (H.filter fun x => spokes G H x = 8).card = 8)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8) (hup : Bare G u p)
    (hSix : (K.anchors ∩ H.filter (fun x => spokes G H x = 8)).card = 6)
    (hp2 : (noPMixedLeaves G H p).card = 2) :
    let X := H \ H.filter fun x => spokes G H x = 8
    let L := noPMixedLeaves G H
    z ∈ X → (L z).card = 0 → (∀ q ∈ X.erase z, (L q).card = 2) →
      ∀ l ∉ H, bareContacts G K.anchors l ≤ 2 := by
  intro X L hz hz0 hD
  let U := H.filter fun x => spokes G H x = 8
  let J := K.anchors
  let S := J ∩ H
  have hT : J ∩ X = {p} := K.six_exterior_single hH h8 huH hu8 hpH hp8 hSix
  have hRest := K.six_selected_grade_bound ctx hH hAlpha hP h8 huH hu8 hpH hp8 hSix
  by_cases hpB : bareDegree G p ≤ 9
  · have hGrade : ∀ x ∈ J ∩ H, bareDegree G x ≤ 9 := fun x hx => by
      by_cases h : x = p
      · exact h.symm ▸ hpB
      · exact hRest x (mem_erase.mpr ⟨h,hx⟩)
    exact fun l hl => (K.grade_nine_terminal ctx hAlpha hpH hup hGrade).2 l (fun e => hl (e.symm ▸ huH))
  have hB10 : bareDegree G p = 10 := by
    have h := rank_twelve_no_p_eight_mark_grade_le_ten ctx hH hAlpha hP h8 hpH
    omega
  have hpz : p ≠ z := fun e => by rw [e,hz0] at hp2; omega
  have hzJ : z ∉ J := fun h => hpz (mem_singleton.mp (hT ▸ mem_inter.mpr ⟨h,hz⟩)).symm
  have hzCol : bareContacts G S z ≤ 1 := by
    have h := K.exterior_column_split z
    change bareContacts G S z = (J ∩ L z).card + bareContacts G (J ∩ X) z at h
    rw [hT,show L z = ∅ from card_eq_zero.mp hz0,inter_empty,card_empty,zero_add] at h
    rw [h]
    exact (card_le_card (filter_subset _ _)).trans_eq (card_singleton p)
  have hCost := K.exterior_deficiency_bound hpH huH hu8
  change (7 - spokes G H p) + (∑ y ∈ X \ J, (2 - bareContacts G S y)) ≤ 2 at hCost
  have hZ := single_le_sum (s := X \ J) (f := fun y => 2 - bareContacts G S y)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨hz,hzJ⟩)
  have hpC6 : spokes G H p = 6 := by
    have hOne : 1 ≤ ∑ y ∈ X \ J, (2 - bareContacts G S y) := by omega
    have hCost' : (7 - spokes G H p) + 1 ≤ 2 := (Nat.add_le_add_left hOne _).trans hCost
    have hHi : spokes G H p ≤ 8 := ctx.spokesCap p hpH
    have hNe : spokes G H p ≠ 7 := rank_twelve_no_p_large_excludes_ten_seven ctx hH hAlpha hP h8.ge hpH hB10
    generalize hVal : spokes G H p = c at hCost' hHi hNe hp8 ⊢
    omega
  have hXCount : bareContacts G X p = 2 := by
    obtain ⟨hRow,hRowC⟩ := ManyHigh.bare_row_cut (G := G) (H := H) p
    rw [hRowC,hB10,hpC6] at hRow
    have h := bareContacts_partition (G := G) (I := H) (H := U) p
    rw [inter_eq_right.mpr (show U ⊆ H from filter_subset _ _)] at h
    change bareContacts G X p + (L p).card = bareContacts G H p at h
    change (L p).card = 2 at hp2
    omega
  obtain ⟨q,hq,hqz⟩ := exists_mem_ne (by change 1 < bareContacts G X p; omega :
    1 < (X.filter (Bare G p)).card) z
  obtain ⟨hqX,hpq⟩ := mem_filter.mp hq
  have hq2 := hD q (mem_erase.mpr ⟨hqz,hqX⟩)
  have hqH := (mem_sdiff.mp hqX).1
  have hKeep := K.six_double_keeps_other_leaves ctx hH hAlpha hP h8 hSix hp2 hpH hqH hpq.1.ne
  have hqCol : 3 ≤ bareContacts G S q := by
    have h := K.exterior_column_split q
    change bareContacts G S q = (J ∩ L q).card + bareContacts G (J ∩ X) q at h
    rw [inter_eq_right.mpr hKeep,hq2,hT] at h
    have h1 : 0 < bareContacts G {p} q := card_pos.mpr ⟨p,mem_filter.mpr ⟨mem_singleton_self _,flipBare hpq⟩⟩
    omega
  have hqJ : q ∉ J := fun h => K.indep K.center_selected h hpq.1.ne hpq.1
  have hqu : q ≠ u := fun h => (mem_sdiff.mp hqX).2 (h.symm ▸ mem_filter.mpr ⟨huH,hu8⟩)
  exact K.six_offroot_high_excess_no_low ctx hH hAlpha hP h8 huH hu8 hpH hp8 hup hSix
    (mem_erase.mpr ⟨hqu,mem_sdiff.mpr ⟨hqH,hqJ⟩⟩) hqCol

#print axioms four_stars_no_low_excess
end Erdos151.Order67.EightMixedProbe
