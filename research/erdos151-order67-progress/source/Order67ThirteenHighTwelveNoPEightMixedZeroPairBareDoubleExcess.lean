import Order67ThirteenHighTwelveNoPEightMixedTwoColumnBudget
import Order67ThirteenHighTwelveNoPEightMixedDoubleSix

/-! A grade-ten double with a bare pair of single centers has an excess high column. -/
namespace Erdos151.Order67.EightMixedProbe

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)

open Classical in
theorem zero_pair_bare_singles_double_no_low_excess
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p d e : Fin 67}
    (K : EightMixedProbe G H u p) (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (h8 : (H.filter fun x => spokes G H x = 8).card = 8)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8) (hup : Bare G u p)
    (hp2 : (noPMixedLeaves G H p).card = 2) (hde : Bare G d e) :
    let X := H \ H.filter fun x => spokes G H x = 8
    let L := noPMixedLeaves G H
    d ∈ X → e ∈ X → (L d).card = 1 → (L e).card = 1 →
      (∀ q ∈ X, q ≠ d → q ≠ e → (L q).card = 2) →
      ∀ l ∉ H, bareContacts G K.anchors l ≤ 2 := by
  intro X L hd he hd1 he1 hD
  let U := H.filter fun x => spokes G H x = 8
  let J := K.anchors
  let S := J ∩ H
  rcases K.mark_count with hFive | hSix
  · exact fun l hl => (K.five_terminal_grade ctx hH hAlpha hP h8 hpH hup hFive).2 l (fun h => hl (h.symm ▸ huH))
  have hT : J ∩ X = {p} := K.six_exterior_single hH h8 huH hu8 hpH hp8 hSix
  by_cases hpB : bareDegree G p ≤ 9
  · have hRest := K.six_selected_grade_bound ctx hH hAlpha hP h8 huH hu8 hpH hp8 hSix
    have hGrade : ∀ x ∈ J ∩ H, bareDegree G x ≤ 9 := fun x hx => by
      by_cases h : x = p
      · exact h.symm ▸ hpB
      · exact hRest x (mem_erase.mpr ⟨h,hx⟩)
    exact fun l hl => (K.grade_nine_terminal ctx hAlpha hpH hup hGrade).2 l (fun h => hl (h.symm ▸ huH))
  have hp10 : bareDegree G p = 10 := by
    have h := rank_twelve_no_p_eight_mark_grade_le_ten ctx hH hAlpha hP h8 hpH
    omega
  have hpL : (L p).card = 2 := hp2
  have hdp : d ≠ p := fun h => by rw [h,hpL] at hd1; omega
  have hep : e ≠ p := fun h => by rw [h,hpL] at he1; omega
  have hMiss : (¬ Bare G d p) ∨ (¬ Bare G e p) := by
    by_contra! h
    exact hde.2 ⟨p,h.1.1.symm,h.2.1.symm⟩
  obtain ⟨t,ht,htp,ht1,htMiss⟩ : ∃ t ∈ X, t ≠ p ∧ (L t).card = 1 ∧ ¬ Bare G t p :=
    hMiss.elim (fun h => ⟨d,hd,hdp,hd1,h⟩) (fun h => ⟨e,he,hep,he1,h⟩)
  have htY : t ∈ X \ J := mem_sdiff.mpr ⟨ht,fun h => htp (mem_singleton.mp (hT ▸ mem_inter.mpr ⟨h,ht⟩))⟩
  have htCol : bareContacts G S t ≤ 1 := by
    have h := K.exterior_column_split t
    change bareContacts G S t = (J ∩ L t).card + bareContacts G (J ∩ X) t at h
    rw [hT] at h
    have h0 : bareContacts G ({p} : Finset (Fin 67)) t = 0 := by
      change (({p} : Finset (Fin 67)).filter (Bare G t)).card = 0
      simp [filter_singleton,htMiss]
    rw [h0,add_zero] at h
    have hLe := card_le_card (inter_subset_right : J ∩ L t ⊆ L t)
    omega
  have hCost := K.exterior_deficiency_bound hpH huH hu8
  change (7 - spokes G H p) + (∑ t ∈ X \ J, (2 - bareContacts G S t)) ≤ 2 at hCost
  have htTerm := single_le_sum (s := X \ J) (f := fun t => 2 - bareContacts G S t)
    (fun _ _ => Nat.zero_le _) htY
  have hp6 : spokes G H p = 6 := by
    have hOne : 1 ≤ ∑ y ∈ X \ J, (2 - bareContacts G S y) := by omega
    have hCost' : (7 - spokes G H p) + 1 ≤ 2 := (Nat.add_le_add_left hOne _).trans hCost
    have hHi : spokes G H p ≤ 8 := ctx.spokesCap p hpH
    have hNe : spokes G H p ≠ 7 := rank_twelve_no_p_large_excludes_ten_seven ctx hH hAlpha hP h8.ge hpH hp10
    generalize hVal : spokes G H p = c at hCost' hHi hNe hp8 ⊢
    omega
  have hXCount : bareContacts G X p = 2 := by
    obtain ⟨hRow,hRowC⟩ := ManyHigh.bare_row_cut (G := G) (H := H) p
    rw [hRowC,hp10,hp6] at hRow
    have h := bareContacts_partition (G := G) (I := H) (H := U) p
    rw [inter_eq_right.mpr (show U ⊆ H from filter_subset _ _)] at h
    change bareContacts G X p + (L p).card = bareContacts G H p at h
    omega
  obtain ⟨q,hq,hqd,hqe,hpq⟩ : ∃ q ∈ X, q ≠ d ∧ q ≠ e ∧ Bare G p q := by
    by_contra! hn
    have hSub : X.filter (Bare G p) ⊆ {d,e} := by
      intro y hy
      obtain ⟨hyX,hpy⟩ := mem_filter.mp hy
      by_cases h : y = d
      · exact h.symm ▸ mem_insert_self _ _
      · by_cases heq : y = e
        · exact heq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
        · exact (hn y hyX h heq hpy).elim
    have hEq : X.filter (Bare G p) = {d,e} := eq_of_subset_of_card_le hSub (by
      change ({d,e} : Finset (Fin 67)).card ≤ bareContacts G X p
      rw [card_insert_of_notMem (fun h => hde.1.ne (mem_singleton.mp h)),card_singleton,hXCount])
    have hdBare : Bare G p d := (mem_filter.mp (hEq.symm ▸ mem_insert_self d {e})).2
    have heBare : Bare G p e := (mem_filter.mp (hEq.symm ▸ mem_insert_of_mem (mem_singleton_self e))).2
    exact hMiss.elim (fun h => h (flipBare hdBare)) (fun h => h (flipBare heBare))
  have hq2 := hD q hq hqd hqe
  have hqH := (mem_sdiff.mp hq).1
  have hKeep := K.six_double_keeps_other_leaves ctx hH hAlpha hP h8 hSix hp2 hpH hqH hpq.1.ne
  have hqCol : 3 ≤ bareContacts G S q := by
    have h := K.exterior_column_split q
    change bareContacts G S q = (J ∩ L q).card + bareContacts G (J ∩ X) q at h
    rw [inter_eq_right.mpr hKeep,hq2,hT] at h
    have h1 : 0 < bareContacts G {p} q := card_pos.mpr ⟨p,mem_filter.mpr ⟨mem_singleton_self _,flipBare hpq⟩⟩
    omega
  have hqJ : q ∉ J := fun h => K.indep K.center_selected h hpq.1.ne hpq.1
  have hqu : q ≠ u := fun h => (mem_sdiff.mp hq).2 (h.symm ▸ mem_filter.mpr ⟨huH,hu8⟩)
  exact K.six_offroot_high_excess_no_low ctx hH hAlpha hP h8 huH hu8 hpH hp8 hup hSix
    (mem_erase.mpr ⟨hqu,mem_sdiff.mpr ⟨hqH,hqJ⟩⟩) hqCol

#print axioms zero_pair_bare_singles_double_no_low_excess
end Erdos151.Order67.EightMixedProbe
