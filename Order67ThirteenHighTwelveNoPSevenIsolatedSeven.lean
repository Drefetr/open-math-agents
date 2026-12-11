import Order67ThirteenHighTwelveNoPSevenIsolatedGrades

/-! With seven isolated marks, no exterior grade-nine high has seven spokes. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow)
open TwelveHighUpper (eightTenHighs omitted_of_positive_low_contacts)

open Classical in
theorem rank_twelve_no_p_seven_isolated_nine_seven_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h7 : (H.filter fun x => spokes G H x = 8).card = 7)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v)
    (hpH : p ∈ H) (hp9 : bareDegree G p = 9) (hp7 : spokes G H p = 7) : False := by
  let U := H.filter fun x => spokes G H x = 8
  obtain ⟨J,m,hJ,hLocal,hChain,hSize,hWidth,hRet,hTotal⟩ := rank_twelve_bare_row_local_successor_profile (H := H) p
  let k := (J ∩ U).card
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
  have hk : k ≤ 2 * m := by omega
  have hBudget := rank_twelve_no_p_isolated_marked_budget_by_count ctx hH hAlpha hP hIso hJ hpH hpJ
  change effective G J + bareContacts G (J \ H) p + _ ≤ 5 * J.card + 2 * (13 - U.card) + 3 * k +
    (if spokes G H p = 8 then 2 else 0) at hBudget
  rw [if_neg (by omega : spokes G H p ≠ 8),show U.card = 7 from h7] at hBudget
  have hB := rank_twelve_no_p_seven_isolated_raw_cap (J := J) ctx hH hAlpha hP h7 hIso
  change _ + k ≤ 5 * J.card + 4 * (J ∩ H).card at hB
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
  have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,hpJ⟩)
  rcases (show J.card = 9 ∨ J.card = 10 ∨ J.card = 11 ∨ J.card = 12 by omega) with h9 | h10 | h11 | h12
  · have hFloor : 52 ≤ effective G J := effective_floor_at_local_nine ctx.fourFree ctx.no14 hJ hLocal h9
    omega
  · have hFloor : 63 ≤ effective G J := effective_floor_at_local_ten ctx.fourFree ctx.no14 hJ hLocal h10
    omega
  · have hFloor : 74 ≤ effective G J := effective_floor_at_local_eleven ctx.fourFree ctx.no14 hJ hLocal h11
    omega
  · have hFloor : 84 ≤ effective G J := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hJ hLocal h12
    omega

#print axioms rank_twelve_no_p_seven_isolated_nine_seven_impossible

open Classical in
theorem rank_twelve_no_p_seven_isolated_deficit_raw_cap
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h7 : (H.filter fun x => spokes G H x = 8).card = 7)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v) :
    (∑ x ∈ J, bareDegree G x) ≤ 5 * J.card + 3 * (J ∩ H).card + (∑ x ∈ J ∩ H, (7 - spokes G H x)) := by
  let S := J ∩ H
  have hCap (x : Fin 67) (hx : x ∈ S) : bareDegree G x ≤ 8 + (7 - spokes G H x) := by
    have hxH := (mem_inter.mp hx).2
    have h8 := ctx.spokesCap x hxH
    have h9 := rank_twelve_no_p_seven_isolated_grade_le_nine ctx hH hAlpha hP h7 hIso hxH
    by_contra! h
    have hb : bareDegree G x = 9 := by omega
    rcases (show spokes G H x = 7 ∨ spokes G H x = 8 by omega) with h7' | h8'
    · exact rank_twelve_no_p_seven_isolated_nine_seven_impossible ctx hH hAlpha hP h7 hIso hxH hb h7'
    · have hZero : bareContacts G H x = 0 := card_eq_zero.mpr
        (eq_empty_iff_forall_notMem.mpr (fun y h => hIso x hxH h8' y (mem_filter.mp h).1 (mem_filter.mp h).2.1))
      obtain ⟨hCut,hRow⟩ := ManyHigh.bare_row_cut (G := G) (H := H) x
      rw [hRow,hZero,h8',hb] at hCut
      omega
  have h := sum_le_sum hCap
  rw [sum_add_distrib,sum_const,smul_eq_mul] at h
  have hSize := card_sdiff_add_card_inter J H
  have hRaw := ctx.raw_partition_bound J
  change (∑ x ∈ J, bareDegree G x) ≤ 5 * (J \ H).card + ∑ x ∈ S, bareDegree G x at hRaw
  change (J \ H).card + S.card = J.card at hSize
  change (∑ x ∈ J, bareDegree G x) ≤ 5 * J.card + 3 * S.card +
    ∑ x ∈ S, (7 - spokes G H x)
  omega

#print axioms rank_twelve_no_p_seven_isolated_deficit_raw_cap
end Erdos151.Order67
