import Order67ThirteenHighTwelveNoPSixSevenSpokeGradeCapRound4
import Order67ThirteenHighTwelveBareRowSuccessor

/-! An inactive ten-six high has only seven-spoke high bare neighbors. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow)
open TwelveHighUpper (eightTenHighs omitted_of_positive_low_contacts)
open Classical in
theorem rank_twelve_no_p_six_inactive_ten_six_neighbors_seven_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h6 : (H.filter fun y => spokes G H y = 8).card = 6)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hp6 : spokes G H p = 6)
    (hp0 : bareContacts G (H.filter fun y => spokes G H y = 8) p = 0) :
    ∀ x ∈ bareRow G p ∩ H, spokes G H x = 7 := by
  let U := H.filter fun y => spokes G H y = 8
  let A := bareRow G p
  have hAU : A ∩ U = ∅ := by
    have he : A ∩ U = U.filter (Bare G p) := by ext x; simp [A,bareRow,and_comm]
    rw [he]
    apply card_eq_zero.mp
    exact hp0
  obtain ⟨J,m,hJ,hLocal,hChain,hSize,hWidth,hLow,hTot⟩ := rank_twelve_bare_row_local_successor_profile (H := H) p
  let S := J ∩ H
  let T := J ∩ U
  let δ := ∑ x ∈ S, (7 - spokes G H x)
  have hTop := hJ.card_le_indepNum.trans_eq hAlpha
  have hm : m ≤ 2 := by omega
  have hpJ := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) p)
  have hUK := enlargement_chain_high_count (H := U) hChain
  change T.card + ((A ∩ U) \ J).card ≤ (A ∩ U).card + 2 * m at hUK
  rw [hAU] at hUK
  simp only [empty_sdiff,card_empty] at hUK
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
  have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,hpJ⟩)
  have hEach (x : Fin 67) (hx : x ∈ S) : bareDegree G x ≤ 9 + (7 - spokes G H x) :=
    rank_twelve_no_p_six_deficit_grade_cap_round4 ctx hH hAlpha hP h6 x (mem_inter.mp hx).2
  have hSum := sum_le_sum hEach
  rw [sum_add_distrib,sum_const,smul_eq_mul] at hSum
  change (∑ x ∈ S, bareDegree G x) ≤ S.card * 9 + δ at hSum
  have hB := ctx.raw_partition_bound J
  change (∑ x ∈ J, bareDegree G x) ≤ 5 * (J \ H).card + ∑ x ∈ S, bareDegree G x at hB
  have hCut := card_sdiff_add_card_inter J H
  change (J \ H).card + S.card = J.card at hCut
  change S.card ≤ bareDegree G p - spokes G H p + 2 * m at hWidth
  have hBudget {f : ℕ} (hf : f ≤ effective G J) :=
    rank_twelve_no_p_marked_crossing_budget ctx hH hAlpha hP hJ hpH hpJ hf
  have hInit : (A ∩ H).card = 4 := by
    have hc := (ManyHigh.bare_row_cut (G := G) (H := H) p).1
    change (A ∩ H).card + spokes G H p = bareDegree G p at hc
    omega
  have hm2 : m = 2 := by
    by_contra hn
    rcases (show m = 0 ∨ m = 1 by omega) with h0 | h1
    · have hf : 63 ≤ effective G J := effective_floor_at_local_ten ctx.fourFree ctx.no14 hJ hLocal (by omega)
      have hMark := hBudget hf
      change 63 + U.card + bareContacts G (J \ H) p + δ + _ + _ ≤
        5 * J.card + 26 + (if spokes G H p = 8 then 1 else 0) + 2 * T.card at hMark
      rw [if_neg (show spokes G H p ≠ 8 by omega),show U.card = 6 from h6] at hMark
      omega
    · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven ctx.fourFree ctx.no14 hJ hLocal (by omega)
      have hMark := hBudget hf
      change 74 + U.card + bareContacts G (J \ H) p + δ + _ + _ ≤
        5 * J.card + 26 + (if spokes G H p = 8 then 1 else 0) + 2 * T.card at hMark
      rw [if_neg (show spokes G H p ≠ 8 by omega),show U.card = 6 from h6] at hMark
      omega
  have hf : 84 ≤ effective G J := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hJ hLocal (by omega)
  have hMark := hBudget hf
  change 84 + U.card + bareContacts G (J \ H) p + δ + _ + _ ≤
    5 * J.card + 26 + (if spokes G H p = 8 then 1 else 0) + 2 * T.card at hMark
  rw [if_neg (show spokes G H p ≠ 8 by omega),show U.card = 6 from h6] at hMark
  have hDelta : δ = 0 := by omega
  have hS8 : S.card = 8 := by omega
  have hGain : (J ∩ H).card = (A ∩ H).card + 2 * m := by change S.card = _; omega
  have hKeep := (enlargement_chain_of_full_high_gain (H := H) hChain hGain).1
  intro x hx
  have hxJ := hKeep hx
  have hxH := (mem_inter.mp hx).2
  have hxS : x ∈ S := mem_inter.mpr ⟨hxJ,hxH⟩
  have hDef := single_le_sum (s := S) (f := fun x => 7 - spokes G H x) (fun _ _ => Nat.zero_le _) hxS
  change 7 - spokes G H x ≤ δ at hDef
  have hxNot8 : spokes G H x ≠ 8 := by
    intro hh
    have hxAU : x ∈ A ∩ U := mem_inter.mpr ⟨(mem_inter.mp hx).1,mem_filter.mpr ⟨hxH,hh⟩⟩
    rw [hAU] at hxAU
    simp at hxAU
  have hc := ctx.spokesCap x hxH
  omega

#print axioms rank_twelve_no_p_six_inactive_ten_six_neighbors_seven_round4
end Erdos151.Order67
