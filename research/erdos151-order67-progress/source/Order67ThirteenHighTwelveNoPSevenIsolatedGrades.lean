import Order67ThirteenHighTwelveNoPIsolatedBudget
import Order67ThirteenHighTwelveNoPSevenMixedGrade

/-! Ordinarily isolated marked highs force the exterior grades down to nine. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs omitted_of_positive_low_contacts)

open Classical in
theorem rank_twelve_no_p_seven_isolated_grade_le_nine
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h7 : (H.filter fun x => spokes G H x = 8).card = 7)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v) (hpH : p ∈ H) : bareDegree G p ≤ 9 := by
  by_contra! hn
  let U := H.filter fun x => spokes G H x = 8
  let X := H \ U
  have hCeiling := rank_twelve_no_p_seven_mark_grade_le_ten ctx hH hAlpha hP h7 hpH
  have hp10 : bareDegree G p = 10 := by omega
  have hp8 : spokes G H p ≠ 8 := by
    intro h
    have hEnv := rank_twelve_no_p_high_grade_cap ctx hH hAlpha hP hpH
    omega
  have hpX : p ∈ X := mem_sdiff.mpr ⟨hpH,fun h => hp8 (mem_filter.mp h).2⟩
  have hX6 : X.card = 6 := by
    change (H \ U).card = 6
    rw [card_sdiff_of_subset (show U ⊆ H from filter_subset _ _),hH,show U.card = 7 from h7]
  have hRow : H.filter (Bare G p) ⊆ X.erase p := by
    intro q hq
    obtain ⟨hqH,hpq⟩ := mem_filter.mp hq
    exact mem_erase.mpr ⟨hpq.1.ne.symm,mem_sdiff.mpr ⟨hqH,fun h => hIso q hqH (mem_filter.mp h).2 p hpH hpq.1.symm⟩⟩
  have hHigh := card_le_card hRow
  rw [card_erase_of_mem hpX,hX6] at hHigh
  change bareContacts G H p ≤ 6 - 1 at hHigh
  obtain ⟨hCut,hEq⟩ := bare_row_cut (G := G) (H := H) p
  rw [hEq,hp10] at hCut
  have hp5 : 5 ≤ spokes G H p := by omega
  obtain ⟨J,m,hJ,hLocal,hChain,hSize,_,hRet,_⟩ := rank_twelve_bare_row_local_successor_profile (H := H) p
  have hTop := hJ.card_le_indepNum.trans_eq hAlpha
  have hpJ := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) p)
  have hU0 : bareRow G p ∩ U = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨hqB,hqU⟩ := mem_inter.mp hq
    obtain ⟨hqH,hq8⟩ := mem_filter.mp hqU
    exact hIso q hqH hq8 p hpH (mem_filter.mp hqB).2.1.symm
  have hGrow := enlargement_chain_high_count (H := U) hChain
  rw [hU0,card_empty,zero_add] at hGrow
  have hBudget := rank_twelve_no_p_isolated_marked_budget_by_count ctx hH hAlpha hP hIso hJ hpH hpJ
  change effective G J + bareContacts G (J \ H) p + _ ≤ 5 * J.card + 2 * (13 - U.card) +
    3 * (J ∩ U).card + (if spokes G H p = 8 then 2 else 0) at hBudget
  rw [if_neg hp8,show U.card = 7 from h7] at hBudget
  rcases (show J.card = 10 ∨ J.card = 11 ∨ J.card = 12 by omega) with h10 | h11 | h12
  · have hFloor : 63 ≤ effective G J := effective_floor_at_local_ten ctx.fourFree ctx.no14 hJ hLocal h10
    omega
  · have hFloor : 74 ≤ effective G J := effective_floor_at_local_eleven ctx.fourFree ctx.no14 hJ hLocal h11
    omega
  · have hFloor : 84 ≤ effective G J := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hJ hLocal h12
    omega

#print axioms rank_twelve_no_p_seven_isolated_grade_le_nine

open Classical in
theorem rank_twelve_no_p_seven_isolated_raw_cap
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h7 : (H.filter fun x => spokes G H x = 8).card = 7)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v) :
    let U := H.filter fun x => spokes G H x = 8
    (∑ x ∈ J, bareDegree G x) + (J ∩ U).card ≤ 5 * J.card + 4 * (J ∩ H).card := by
  intro U
  let S := J ∩ H
  let T := J ∩ U
  have hBound (x : Fin 67) (hx : x ∈ S) : bareDegree G x + (if x ∈ T then 1 else 0) ≤ 9 := by
    have hxH := (mem_inter.mp hx).2
    by_cases hxT : x ∈ T
    · have hx8 := (mem_filter.mp (mem_inter.mp hxT).2).2
      have hZero : bareContacts G H x = 0 := card_eq_zero.mpr
        (eq_empty_iff_forall_notMem.mpr (fun y h => hIso x hxH hx8 y (mem_filter.mp h).1 (mem_filter.mp h).2.1))
      obtain ⟨hCut,hRow⟩ := bare_row_cut (G := G) (H := H) x
      rw [hRow,hZero,hx8] at hCut
      rw [if_pos hxT]
      omega
    · rw [if_neg hxT,add_zero]
      exact rank_twelve_no_p_seven_isolated_grade_le_nine ctx hH hAlpha hP h7 hIso hxH
  have hSum := sum_le_sum hBound
  have hTS : T ⊆ S := inter_subset_inter_left (show U ⊆ H from filter_subset _ _)
  rw [sum_add_distrib,sum_boole,filter_mem_eq_inter,inter_eq_right.mpr hTS,sum_const,smul_eq_mul] at hSum
  change (∑ x ∈ S, bareDegree G x) + T.card ≤ S.card * 9 at hSum
  have hSize := card_sdiff_add_card_inter J H
  have hRaw := ctx.raw_partition_bound J
  change (∑ x ∈ J, bareDegree G x) ≤ 5 * (J \ H).card + ∑ x ∈ S, bareDegree G x at hRaw
  change (J \ H).card + S.card = J.card at hSize
  change (∑ x ∈ J, bareDegree G x) + T.card ≤ 5 * J.card + 4 * S.card
  omega

#print axioms rank_twelve_no_p_seven_isolated_raw_cap
end Erdos151.Order67
