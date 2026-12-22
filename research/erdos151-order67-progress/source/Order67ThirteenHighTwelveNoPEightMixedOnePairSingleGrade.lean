import Order67ThirteenHighTwelveNoPEightMixedOnePairAttachment
import Order67ThirteenHighTwelveNoPEightMixedSixRawCap

/-! The two single centers have seven spokes and grade nine. -/
namespace Erdos151.Order67.EightMixedProbe

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)

open Classical in
theorem one_pair_single_grade {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p z t : Fin 67}
    (K : EightMixedProbe G H u p) (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (h8 : (H.filter fun x => spokes G H x = 8).card = 8)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8) (hup : Bare G u p) :
    let X := H \ H.filter fun x => spokes G H x = 8
    let L := noPMixedLeaves G H
    z ∈ X → (L z).card = 0 → Bare G z p →
    t ∈ X → t ≠ p → (L t).card = 1 → Bare G z t → bareDegree G p = 9 ∧ spokes G H p = 7 := by
  intro X L hz hz0 hzp ht htp ht1 hzt
  let U := H.filter fun x => spokes G H x = 8
  let J := K.anchors
  let S := J ∩ H
  let Y := X \ J
  have hpX : p ∈ X := mem_sdiff.mpr ⟨hpH,fun h => hp8 (mem_filter.mp h).2⟩
  rcases K.mark_count with hFive | hSix
  · exact K.five_center_grade ctx hH hAlpha hP h8 hpH hup hFive p (mem_inter.mpr ⟨K.center_selected,hpX⟩)
  have hT : J ∩ X = {p} := K.six_exterior_single hH h8 huH hu8 hpH hp8 hSix
  have miss {q : Fin 67} (hq : q ∈ X) (hqp : q ≠ p) : q ∈ Y := mem_sdiff.mpr ⟨hq,fun h =>
    hqp (mem_singleton.mp (hT ▸ mem_inter.mpr ⟨h,hq⟩))⟩
  have hzY := miss hz hzp.1.ne
  have htY := miss ht htp
  have hNo : ¬ Bare G t p := fun h => hzp.2 ⟨t,hzt.1.symm,h.1⟩
  have hZ1 : bareContacts G S z ≤ 1 := by
    have h := K.exterior_column_split z
    change bareContacts G S z = (J ∩ L z).card + bareContacts G (J ∩ X) z at h
    rw [hT,show L z = ∅ from card_eq_zero.mp hz0,inter_empty,card_empty,zero_add] at h
    rw [h]
    exact (card_le_card (filter_subset _ _)).trans_eq (card_singleton p)
  have hT1 : bareContacts G S t ≤ 1 := by
    have h := K.exterior_column_split t
    change bareContacts G S t = (J ∩ L t).card + bareContacts G (J ∩ X) t at h
    rw [hT] at h
    have h0 : bareContacts G ({p} : Finset (Fin 67)) t = 0 := by
      change (({p} : Finset (Fin 67)).filter (Bare G t)).card = 0
      simp [filter_singleton,hNo]
    have hLe := card_le_card (inter_subset_right : J ∩ L t ⊆ L t)
    omega
  let d (q : Fin 67) := 2 - bareContacts G S q
  have hPair : ({z,t} : Finset (Fin 67)) ⊆ Y := insert_subset hzY (singleton_subset_iff.mpr htY)
  have hFew := sum_le_sum_of_subset_of_nonneg (f := d) hPair (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (fun h => hzt.1.ne (mem_singleton.mp h)),sum_singleton] at hFew
  change (2 - bareContacts G S z) + (2 - bareContacts G S t) ≤ ∑ q ∈ Y, (2 - bareContacts G S q) at hFew
  have hCost := K.exterior_deficiency_bound hpH huH hu8
  change (7 - spokes G H p) + (∑ q ∈ Y, (2 - bareContacts G S q)) ≤ 2 at hCost
  have hp7 : spokes G H p = 7 := by have h := ctx.spokesCap p hpH; omega
  have hpB9 : bareDegree G p ≤ 9 := by
    have h := rank_twelve_no_p_eight_mark_grade_le_ten ctx hH hAlpha hP h8 hpH
    have hNe (e : bareDegree G p = 10) : spokes G H p ≠ 7 :=
      rank_twelve_no_p_large_excludes_ten_seven ctx hH hAlpha hP h8.ge hpH e
    by_contra! hn
    exact hNe (by omega) hp7
  have hRest := K.six_selected_grade_bound ctx hH hAlpha hP h8 huH hu8 hpH hp8 hSix
  have hGrade : ∀ x ∈ J ∩ H, bareDegree G x ≤ 9 := fun x hx => by
    by_cases h : x = p
    · exact h.symm ▸ hpB9
    · exact hRest x (mem_erase.mpr ⟨h,hx⟩)
  exact ⟨(K.grade_nine_terminal ctx hAlpha hpH hup hGrade).1 p (mem_inter.mpr ⟨K.center_selected,hpH⟩),hp7⟩

#print axioms one_pair_single_grade
end Erdos151.Order67.EightMixedProbe
