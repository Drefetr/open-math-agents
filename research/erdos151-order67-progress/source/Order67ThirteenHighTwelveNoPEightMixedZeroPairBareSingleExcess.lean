import Order67ThirteenHighTwelveNoPEightMixedZeroPairSingleOmission

/-! A grade-ten single with a bare edge to the other single must oversupply a double column. -/
namespace Erdos151.Order67.EightMixedProbe

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)

open Classical in
theorem zero_pair_bare_singles_single_no_low_excess
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p e : Fin 67}
    (K : EightMixedProbe G H u p) (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (h8 : (H.filter fun x => spokes G H x = 8).card = 8)
    (hI0 : (noPEightIsolates G H).card = 0) (hM0 : (noPEightPairMembers G H).card = 0)
    (hu : u ∈ noPMixedLeaves G H p) (hp1 : (noPMixedLeaves G H p).card = 1) (hpe : Bare G p e) :
    let U := H.filter fun x => spokes G H x = 8
    let X := H \ U
    let L := noPMixedLeaves G H
    p ∈ X → e ∈ X → (L e).card = 1 → (∀ q ∈ X, q ≠ p → q ≠ e → (L q).card = 2) →
      ∀ l ∉ H, bareContacts G K.anchors l ≤ 2 := by
  intro U X L hp he he1 hD
  let J := K.anchors
  let S := J ∩ H
  obtain ⟨huH,hu8⟩ := mem_filter.mp (mem_filter.mp hu).1
  obtain ⟨hpH,hpU⟩ := mem_sdiff.mp hp
  have hp8 : spokes G H p ≠ 8 := fun h => hpU (mem_filter.mpr ⟨hpH,h⟩)
  have hup : Bare G u p := flipBare (mem_filter.mp hu).2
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
  obtain ⟨v,a,ha,hap,hvA,hvu,hvU,hO,hvJ,hvCol⟩ := K.zero_pair_six_single_other_omission
    ctx hH hAlpha hP h8 hI0 hM0 hu hp1 hSix hp
  have hvH := (mem_filter.mp hvU).1
  have hvE : v ∈ (H \ J).erase u := mem_erase.mpr ⟨hvu,mem_sdiff.mpr ⟨hvH,hvJ⟩⟩
  have hProfile (q : Fin 67) (hq : q ∈ X) (hqp : q ≠ p) : spokes G H p = 6 ∧ 2 ≤ bareContacts G S q := by
    obtain ⟨hqH,hqU⟩ := mem_sdiff.mp hq
    have hqv : q ≠ v := fun h => hqU (h.symm ▸ hvU)
    have hqu : q ≠ u := fun h => hqU (h.symm ▸ (mem_filter.mp hu).1)
    have hqJ : q ∉ J := fun h => hqp (mem_singleton.mp (hT ▸ mem_inter.mpr ⟨h,hq⟩))
    have h := K.two_column_deficiency_bound hpH hvE (mem_erase.mpr ⟨hqu,mem_sdiff.mpr ⟨hqH,hqJ⟩⟩) hqv.symm
    change (7 - spokes G H p) + (2 - bareContacts G S v - (if v ∈ U then 1 else 0)) +
      (2 - bareContacts G S q - (if q ∈ U then 1 else 0)) ≤ 2 at h
    rw [if_pos hvU,if_neg hqU,hvCol] at h
    have hHi : spokes G H p ≤ 8 := ctx.spokesCap p hpH
    have hNe : spokes G H p ≠ 7 := rank_twelve_no_p_large_excludes_ten_seven ctx hH hAlpha hP h8.ge hpH hp10
    generalize hVal : spokes G H p = c at h hHi hNe hp8 ⊢
    omega
  have ⟨hp6,heCol⟩ := hProfile e he hpe.1.ne.symm
  have hCol (q : Fin 67) : bareContacts G S q = (J ∩ L q).card + bareContacts G {p} q := by
    have h := K.exterior_column_split q
    change _ = (J ∩ L q).card + bareContacts G (J ∩ X) q at h
    rwa [hT] at h
  have haE : a ≠ e := by
    intro h
    have hvL : v ∈ L e := h ▸ hvA
    have hEq : L e = {v} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hvL) (by rw [card_singleton,he1])).symm
    have hEmpty : J ∩ L e = ∅ := by
      rw [hEq]
      exact disjoint_iff_inter_eq_empty.mp (Finset.disjoint_singleton_right.mpr (show v ∉ J from hvJ))
    have h := hCol e
    rw [hEmpty,card_empty,zero_add] at h
    have hLe : bareContacts G ({p} : Finset (Fin 67)) e ≤ 1 := (card_le_card (filter_subset _ _)).trans_eq (card_singleton p)
    omega
  have ha2 := hD a ha hap haE
  have hSmall : (J ∩ L a).card ≤ 1 := by
    have hSub : insert v (J ∩ L a) ⊆ L a := insert_subset hvA inter_subset_right
    have h := card_le_card hSub
    rw [card_insert_of_notMem (fun hx => hvJ (mem_inter.mp hx).1)] at h
    change (J ∩ L a).card + 1 ≤ (L a).card at h
    rw [ha2] at h
    omega
  have hpa : Bare G p a := by
    by_contra h
    have h0 : bareContacts G ({p} : Finset (Fin 67)) a = 0 := by
      change (({p} : Finset (Fin 67)).filter (Bare G a)).card = 0
      simp [filter_singleton,show ¬ Bare G a p from fun hh => h (flipBare hh)]
    have hA := hCol a
    rw [h0,add_zero] at hA
    have hFull := (hProfile a ha hap).2
    omega
  have hXCount : bareContacts G X p = 3 := by
    obtain ⟨hRow,hRowC⟩ := ManyHigh.bare_row_cut (G := G) (H := H) p
    rw [hRowC,hp10,hp6] at hRow
    have h := bareContacts_partition (G := G) (I := H) (H := U) p
    rw [inter_eq_right.mpr (show U ⊆ H from filter_subset _ _)] at h
    change bareContacts G X p + (L p).card = bareContacts G H p at h
    have h1 : (L p).card = 1 := hp1
    omega
  obtain ⟨q,hq,hqa,hqe,hpq⟩ : ∃ q ∈ X, q ≠ a ∧ q ≠ e ∧ Bare G p q := by
    by_contra! hn
    have hSub : X.filter (Bare G p) ⊆ {a,e} := by
      intro y hy
      obtain ⟨hyX,hpy⟩ := mem_filter.mp hy
      by_cases h : y = a
      · exact h.symm ▸ mem_insert_self _ _
      · by_cases heq : y = e
        · exact heq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
        · exact (hn y hyX h heq hpy).elim
    have hh := card_le_card hSub
    change bareContacts G X p ≤ ({a,e} : Finset (Fin 67)).card at hh
    rw [card_insert_of_notMem (fun h => haE (mem_singleton.mp h)),card_singleton] at hh
    omega
  have hqH := (mem_sdiff.mp hq).1
  have hqaH := (mem_sdiff.mp ha).1
  have hq2 := hD q hq hpq.1.ne.symm hqe
  have hKeep : L q ⊆ J := by
    intro x hx
    by_contra h
    have hxO : x ∈ U \ J := mem_sdiff.mpr ⟨(mem_filter.mp hx).1,h⟩
    rcases mem_insert.mp (hO ▸ hxO) with h | h
    · exact Finset.disjoint_left.mp (no_p_mixed_leaves_disjoint ctx hH hAlpha hP hqH hpH hpq.1.ne.symm) hx (h.symm ▸ hu)
    · have hxv := mem_singleton.mp h
      exact Finset.disjoint_left.mp (no_p_mixed_leaves_disjoint ctx hH hAlpha hP hqH hqaH hqa) hx (hxv.symm ▸ hvA)
  have hqCol : 3 ≤ bareContacts G S q := by
    have h := hCol q
    rw [inter_eq_right.mpr hKeep,hq2] at h
    have h1 : 0 < bareContacts G {p} q := card_pos.mpr ⟨p,mem_filter.mpr ⟨mem_singleton_self _,flipBare hpq⟩⟩
    omega
  have hqJ : q ∉ J := fun h => K.indep K.center_selected h hpq.1.ne hpq.1
  have hqu : q ≠ u := fun h => (mem_sdiff.mp hq).2 (h.symm ▸ mem_filter.mpr ⟨huH,hu8⟩)
  exact K.six_offroot_high_excess_no_low ctx hH hAlpha hP h8 huH hu8 hpH hp8 hup hSix
    (mem_erase.mpr ⟨hqu,mem_sdiff.mpr ⟨hqH,hqJ⟩⟩) hqCol

#print axioms zero_pair_bare_singles_single_no_low_excess
end Erdos151.Order67.EightMixedProbe
