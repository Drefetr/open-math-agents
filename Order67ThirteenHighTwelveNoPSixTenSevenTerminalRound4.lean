import Order67ThirteenHighTwelveNoPSixNoGradeElevenRound4

/-! A ten-grade seven-spoke high has a forced saturated maximum successor. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow)
open TwelveHighUpper (eightTenHighs omitted_of_positive_low_contacts)
open Classical in
theorem rank_twelve_no_p_six_ten_seven_terminal_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h6 : (H.filter fun y => spokes G H y = 8).card = 6)
    (hvH : v ∈ H) (hv10 : bareDegree G v = 10) (hv7 : spokes G H v = 7) :
    let U := H.filter fun y => spokes G H y = 8
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ J.card = 12 ∧
      EnlargementChain (bareRow G v) J 2 ∧ v ∉ J ∧
      (J ∩ H).card = 7 ∧ (J ∩ U).card = 5 ∧
      5 ≤ bareContacts G (J \ H) v ∧ bareContacts G J v = 8 ∧
      (∑ x ∈ J ∩ H, (7 - spokes G H x)) ≤ 1 ∧
      (∑ x ∈ J, bareDegree G x) = 90 ∧ effective G J = 84 := by
  intro U
  obtain ⟨J,m,hJ,hLocal,hChain,hSize,hWidth,hLow,hTot⟩ := rank_twelve_bare_row_local_successor_profile (H := H) v
  let S := J ∩ H
  let T := J ∩ U
  let E := S \ T
  let δ := ∑ x ∈ S, (7 - spokes G H x)
  have hTS : T ⊆ S := inter_subset_inter_left (filter_subset _ _)
  have hk := card_le_card hTS
  have hkU := card_le_card (show T ⊆ U from inter_subset_right)
  have hTop := hJ.card_le_indepNum.trans_eq hAlpha
  have hm : m ≤ 2 := by omega
  have hvJ := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) v)
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
  have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,hvJ⟩)
  have hHigh (x : Fin 67) (hx : x ∈ H) : bareDegree G x ≤ 10 := by
    have hh := (bare_degree_le_independence_number G x).trans_eq hAlpha
    have hn11 : bareDegree G x ≠ 11 := fun h => rank_twelve_no_p_six_excludes_grade_eleven_round4 ctx hH hAlpha hP h6 hx h
    have hn12 : bareDegree G x ≠ 12 := fun h => rank_twelve_no_p_six_excludes_grade_twelve_round4 ctx hH hAlpha hP h6 hx h
    omega
  have hT (x : Fin 67) (hx : x ∈ T) : bareDegree G x ≤ 9 := by
    obtain ⟨hxH,hx8⟩ := mem_filter.mp (mem_inter.mp hx).2
    have hh := rank_twelve_no_p_high_grade_cap ctx hH hAlpha hP hxH
    omega
  have hE (x : Fin 67) (hx : x ∈ E) : bareDegree G x ≤ 10 := hHigh x (mem_inter.mp (mem_sdiff.mp hx).1).2
  have h1 := sum_le_sum (s := T) hT
  have h2 := sum_le_sum (s := E) hE
  rw [sum_const,smul_eq_mul] at h1 h2
  have hEC := card_sdiff_add_card_inter S T
  rw [inter_eq_right.mpr hTS] at hEC
  change E.card + T.card = S.card at hEC
  have hPart := sum_sdiff (f := bareDegree G) hTS
  change (∑ x ∈ E, bareDegree G x) + (∑ x ∈ T, bareDegree G x) = ∑ x ∈ S, bareDegree G x at hPart
  have hB := ctx.raw_partition_bound J
  change (∑ x ∈ J, bareDegree G x) ≤ 5 * (J \ H).card + ∑ x ∈ S, bareDegree G x at hB
  have hCut := card_sdiff_add_card_inter J H
  change (J \ H).card + S.card = J.card at hCut
  have hCap {f : ℕ} (hf : f ≤ effective G J) :=
    rank_twelve_no_p_marked_crossing_budget ctx hH hAlpha hP hJ hvH hvJ hf
  change S.card ≤ bareDegree G v - spokes G H v + 2 * m at hWidth
  change U.card = 6 at h6
  have hm2 : m = 2 := by
    by_contra hn
    rcases (show m = 0 ∨ m = 1 by omega) with h0 | h1m
    · have hf : 63 ≤ effective G J := effective_floor_at_local_ten ctx.fourFree ctx.no14 hJ hLocal (by omega)
      omega
    · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven ctx.fourFree ctx.no14 hJ hLocal (by omega)
      omega
  have hJ12 : J.card = 12 := by omega
  have hf : 84 ≤ effective G J := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hJ hLocal hJ12
  have hMark := hCap hf
  change 84 + U.card + bareContacts G (J \ H) v + δ + _ + _ ≤
    5 * J.card + 26 + (if spokes G H v = 8 then 1 else 0) + 2 * T.card at hMark
  rw [if_neg (show spokes G H v ≠ 8 by omega),h6,hJ12] at hMark
  have hS7 : S.card = 7 := by omega
  have hT5 : T.card = 5 := by omega
  have hD : δ ≤ 1 := by omega
  have hRaw90 : (∑ x ∈ J, bareDegree G x) = 90 := by omega
  have hEff84 : effective G J = 84 := by omega
  have hContact8 : bareContacts G J v = 8 := by omega
  subst m
  exact ⟨J,hJ,hLocal,hJ12,hChain,hvJ,hS7,hT5,by omega,hContact8,hD,hRaw90,hEff84⟩

#print axioms rank_twelve_no_p_six_ten_seven_terminal_round4
end Erdos151.Order67
