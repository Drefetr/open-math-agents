import Order67ThirteenHighTwelveNoPEightMixedZeroPairSingleOmission
import Order67ThirteenHighTwelveNoPEightMixedZeroPairSinglesEdge

/-! The probe at a single with no bare edge to the other single omits one double leaf. -/
namespace Erdos151.Order67.EightMixedProbe

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem zero_pair_nonbare_single_terminal {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p e : Fin 67}
    (K : EightMixedProbe G H u p) (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (h8 : (H.filter fun x => spokes G H x = 8).card = 8)
    (hI0 : (noPEightIsolates G H).card = 0) (hM0 : (noPEightPairMembers G H).card = 0)
    (hup : u ∈ noPMixedLeaves G H p) (hp1 : (noPMixedLeaves G H p).card = 1)
    (he1 : (noPMixedLeaves G H e).card = 1) (hne : p ≠ e) (hNo : ¬ Bare G p e) :
    let U := H.filter fun x => spokes G H x = 8
    let X := H \ U
    let L := noPMixedLeaves G H
    p ∈ X → e ∈ X → (X.filter fun x => (L x).card = 1) = {p,e} →
      (∀ x ∈ X, x ≠ p → x ≠ e → (L x).card = 2) →
        ∃ v a, a ∈ X ∧ (L a).card = 2 ∧ v ∈ L a ∧ U \ K.anchors = {u,v} ∧
          ∀ x, x ≠ u → bareContacts G K.anchors x ≤ 2 := by
  intro U X L hp he hSingles hD
  let J := K.anchors
  let S := J ∩ H
  obtain ⟨hpH,hpU⟩ := mem_sdiff.mp hp
  obtain ⟨heH,heU⟩ := mem_sdiff.mp he
  obtain ⟨huU,hpu⟩ := mem_filter.mp hup
  obtain ⟨huH,hu8⟩ := mem_filter.mp huU
  have huP : Bare G u p := RankTwelveCrossing.flipBare hpu
  have hp8 : spokes G H p ≠ 8 := fun h => hpU (mem_filter.mpr ⟨hpH,h⟩)
  have hSix : (J ∩ U).card = 6 := by
    rcases K.mark_count with hFive | hSix
    · exact (hNo (K.zero_pair_five_forces_singles_bare ctx hH hAlpha hP h8 huH hu8 hpH hp8 huP hM0 hFive
        p hp e he hne hSingles)).elim
    · exact hSix
  have hT : J ∩ X = {p} := K.six_exterior_single hH h8 huH hu8 hpH hp8 hSix
  have hes : e ∉ J := fun h => hne (mem_singleton.mp (hT ▸ mem_inter.mpr ⟨h,he⟩)).symm
  obtain ⟨v,a,ha,hAp,hvL,hvu,hvU,hEq,hvJ,hvCut⟩ := K.zero_pair_six_single_other_omission
    ctx hH hAlpha hP h8 hI0 hM0 hup hp1 hSix hp
  have hvH := (mem_filter.mp hvU).1
  have heu : e ≠ u := fun h => heU (h.symm ▸ huU)
  have hev : e ≠ v := fun h => heU (h.symm ▸ hvU)
  have hShort := K.two_column_deficiency_bound hpH
    (mem_erase.mpr ⟨hvu,mem_sdiff.mpr ⟨hvH,hvJ⟩⟩)
    (mem_erase.mpr ⟨heu,mem_sdiff.mpr ⟨heH,hes⟩⟩) hev.symm
  change (7 - spokes G H p) + (2 - bareContacts G S v - (if v ∈ U then 1 else 0)) +
    (2 - bareContacts G S e - (if e ∈ U then 1 else 0)) ≤ 2 at hShort
  rw [if_pos hvU,if_neg (show e ∉ U from heU),hvCut] at hShort
  have hECol : bareContacts G S e = (J ∩ L e).card := by
    have h := K.exterior_column_split e
    change _ = (J ∩ L e).card + bareContacts G (J ∩ X) e at h
    rw [hT] at h
    have h0 : bareContacts G ({p} : Finset (Fin 67)) e = 0 := by
      change (({p} : Finset (Fin 67)).filter (Bare G e)).card = 0
      simp [filter_singleton,show ¬ Bare G e p from fun h => hNo (RankTwelveCrossing.flipBare h)]
    simpa [h0] using h
  have hE1 : bareContacts G S e ≤ 1 := by
    rw [hECol]
    exact (card_le_card inter_subset_right).trans_eq he1
  have hAe : a ≠ e := by
    intro h
    have hvE : v ∈ L e := h ▸ hvL
    have hOne : L e = {v} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hvE) (by rw [card_singleton,he1])).symm
    have hEmpty : J ∩ L e = ∅ := by
      rw [hOne]
      exact disjoint_iff_inter_eq_empty.mp (Finset.disjoint_singleton_right.mpr (show v ∉ J from hvJ))
    rw [hECol,hEmpty,card_empty] at hShort
    omega
  have hp7 : spokes G H p = 7 := by
    have hHi := ctx.spokesCap p hpH
    omega
  have hpB : bareDegree G p ≤ 9 := by
    have hHi := rank_twelve_no_p_eight_mark_grade_le_ten ctx hH hAlpha hP h8 hpH
    by_contra! hn
    exact rank_twelve_no_p_large_excludes_ten_seven ctx hH hAlpha hP h8.ge hpH (by omega) hp7
  have hOther := K.six_selected_grade_bound ctx hH hAlpha hP h8 huH hu8 hpH hp8 hSix
  have hG : ∀ t ∈ S, bareDegree G t ≤ 9 := fun t ht => by
    by_cases h : t = p
    · exact h.symm ▸ hpB
    · exact hOther t (mem_erase.mpr ⟨h,ht⟩)
  exact ⟨v,a,ha,hD a ha hAp hAe,hvL,hEq,(K.grade_nine_terminal ctx hAlpha hpH huP hG).2⟩

#print axioms zero_pair_nonbare_single_terminal
end Erdos151.Order67.EightMixedProbe
