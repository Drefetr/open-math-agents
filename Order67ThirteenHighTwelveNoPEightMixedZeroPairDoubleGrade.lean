import Order67ThirteenHighTwelveNoPEightMixedSingleFive

/-! Once the single centers have grade nine, their omitted columns spend both deficit units. -/
namespace Erdos151.Order67.EightMixedProbe

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)

open Classical in
theorem zero_pair_double_grade_of_single_rows
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p d e : Fin 67}
    (K : EightMixedProbe G H u p) (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (h8 : (H.filter fun x => spokes G H x = 8).card = 8)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hup : Bare G u p) (hde : Bare G d e)
    (hdType : bareDegree G d = 9 ∧ spokes G H d = 7) (heType : bareDegree G e = 9 ∧ spokes G H e = 7) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    let L := noPMixedLeaves G H
    p ∈ X → d ∈ X → e ∈ X → (L p).card = 2 → (L d).card = 1 → (L e).card = 1 →
      bareDegree G p = 9 ∧ spokes G H p = 7 := by
  intro U X L hp hd he hp2 hd1 he1
  let J := K.anchors
  let S := J ∩ H
  obtain ⟨hpH,hpU⟩ := mem_sdiff.mp hp
  have hp8 : spokes G H p ≠ 8 := fun h => hpU (mem_filter.mpr ⟨hpH,h⟩)
  rcases K.mark_count with hFive | hSix
  · exact K.five_center_grade ctx hH hAlpha hP h8 hpH hup hFive p (mem_inter.mpr ⟨K.center_selected,hp⟩)
  have hT : J ∩ X = {p} := K.six_exterior_single hH h8 huH hu8 hpH hp8 hSix
  have hSingleRow (a b : Fin 67) (hb : b ∈ X) (hab : Bare G a b)
      (ha1 : (L a).card = 1) (hType : bareDegree G a = 9 ∧ spokes G H a = 7) :
      H.filter (Bare G a) = insert b (L a) := by
    obtain ⟨hbH,hbU⟩ := mem_sdiff.mp hb
    have hSub : insert b (L a) ⊆ H.filter (Bare G a) := insert_subset (mem_filter.mpr ⟨hbH,hab⟩)
      (filter_subset_filter _ (filter_subset _ _))
    symm
    apply eq_of_subset_of_card_le hSub
    have hbL : b ∉ L a := fun h => hbU (mem_filter.mp h).1
    rw [card_insert_of_notMem hbL,ha1]
    obtain ⟨h,h'⟩ := ManyHigh.bare_row_cut (G := G) (H := H) a
    rw [h',hType.1,hType.2] at h
    change bareContacts G H a ≤ 1 + 1
    omega
  have hdp : d ≠ p := fun h => by rw [h,hp2] at hd1; omega
  have hep : e ≠ p := fun h => by rw [h,hp2] at he1; omega
  have hCol (a b : Fin 67) (ha1 : (L a).card = 1) (hbp : p ≠ b)
      (hRow : H.filter (Bare G a) = insert b (L a)) : bareContacts G S a ≤ 1 := by
    have hNo : ¬ Bare G a p := fun h => by
      have hm := hRow ▸ (show p ∈ H.filter (Bare G a) from mem_filter.mpr ⟨hpH,h⟩)
      exact (mem_insert.mp hm).elim hbp (fun h => hpU (mem_filter.mp h).1)
    have h := K.exterior_column_split a
    change bareContacts G S a = (J ∩ L a).card + bareContacts G (J ∩ X) a at h
    rw [hT] at h
    have h0 : bareContacts G ({p} : Finset (Fin 67)) a = 0 := by
      change (({p} : Finset (Fin 67)).filter (Bare G a)).card = 0
      simp [filter_singleton,hNo]
    rw [h0,add_zero] at h
    exact h.le.trans ((card_le_card inter_subset_right).trans_eq ha1)
  have hdCol := hCol d e hd1 hep.symm (hSingleRow d e he hde hd1 hdType)
  have heCol := hCol e d he1 hdp.symm (hSingleRow e d hd (flipBare hde) he1 heType)
  have hOut (a : Fin 67) (ha : a ∈ X) (hap : a ≠ p) : a ∈ (H \ J).erase u := by
    obtain ⟨haH,haU⟩ := mem_sdiff.mp ha
    have hau : a ≠ u := fun h => haU (h.symm ▸ (show u ∈ U from mem_filter.mpr ⟨huH,hu8⟩))
    have haJ : a ∉ J := fun h => hap (mem_singleton.mp (hT ▸ mem_inter.mpr ⟨h,ha⟩))
    exact mem_erase.mpr ⟨hau,mem_sdiff.mpr ⟨haH,haJ⟩⟩
  have hBudget := K.two_column_deficiency_bound hpH (hOut d hd hdp) (hOut e he hep) hde.1.ne
  change (7 - spokes G H p) + (2 - bareContacts G S d - (if d ∈ U then 1 else 0)) +
    (2 - bareContacts G S e - (if e ∈ U then 1 else 0)) ≤ 2 at hBudget
  rw [if_neg (show d ∉ U from (mem_sdiff.mp hd).2),if_neg (show e ∉ U from (mem_sdiff.mp he).2)] at hBudget
  have hp7 : spokes G H p = 7 := by
    have hHi : spokes G H p ≤ 8 := ctx.spokesCap p hpH
    generalize hVal : spokes G H p = c at hBudget hHi hp8 ⊢
    omega
  have hpB : bareDegree G p ≤ 9 := by
    have hHi := rank_twelve_no_p_eight_mark_grade_le_ten ctx hH hAlpha hP h8 hpH
    by_contra! hn
    exact rank_twelve_no_p_large_excludes_ten_seven ctx hH hAlpha hP h8.ge hpH (by omega) hp7
  have hRest := K.six_selected_grade_bound ctx hH hAlpha hP h8 huH hu8 hpH hp8 hSix
  have hGrade : ∀ x ∈ S, bareDegree G x ≤ 9 := fun x hx => by
    by_cases h : x = p
    · exact h.symm ▸ hpB
    · exact hRest x (mem_erase.mpr ⟨h,hx⟩)
  exact ⟨(K.grade_nine_terminal ctx hAlpha hpH hup hGrade).1 p (mem_inter.mpr ⟨K.center_selected,hpH⟩),hp7⟩

#print axioms zero_pair_double_grade_of_single_rows
end Erdos151.Order67.EightMixedProbe
