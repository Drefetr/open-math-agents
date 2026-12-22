import Order67ThirteenHighTwelveNoPSixBareMixedTerminalProfileRound4

/-! A five-mark bare-mixed terminal has at most two exceptional marked highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs omitted_of_positive_low_contacts)
open Classical in
theorem rank_twelve_no_p_six_one_isolate_raw89_terminal_grades_round4
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h6 : (H.filter fun y => spokes G H y = 8).card = 6)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hvH : v ∈ H) (huv : Bare G u v)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ12 : J.card = 12)
    (hvJ : v ∈ J) (hWidth : (J ∩ H).card = 7) (hR : bareContacts G (J \ H) u = 5)
    (hK5 : (J ∩ H.filter (fun y => spokes G H y = 8)).card = 5)
    (hD : (∑ x ∈ J ∩ H, (7 - spokes G H x)) + 8 ≤
      2 * (J ∩ H.filter (fun y => spokes G H y = 8)).card)
    (hRaw89 : (∑ x ∈ J, bareDegree G x) = 89) :
    (H.filter (fun z => spokes G H z = 8 ∧ bareContacts G H z = 0)).card = 1 →
    ∀ x ∈ (J ∩ H) \ (J ∩ H.filter (fun y => spokes G H y = 8)),
      bareDegree G x = 10 ∧ spokes G H x = 6 := by
  intro hIsoOne
  let U := H.filter fun y => spokes G H y = 8
  let S := J ∩ H
  let T := J ∩ U
  let E := U.filter (fun z => bareContacts G H z = 0)
  let P := T \ E
  let Q := S \ T
  have hTS : T ⊆ S := inter_subset_inter_left (filter_subset _ _)
  have huU : u ∈ U := mem_filter.mpr ⟨huH,hu8⟩
  have huJ := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  have hCard := card_sdiff_add_card_inter U J
  rw [inter_comm] at hCard
  change (U \ J).card + T.card = U.card at hCard
  change T.card = 5 at hK5
  change U.card = 6 at h6
  have hOne : (U \ J).card ≤ 1 := by omega
  have huPos : 0 < bareContacts G H u := card_pos.mpr ⟨v,mem_filter.mpr ⟨hvH,huv⟩⟩
  have hET : E ⊆ T := by
    intro z hzE
    obtain ⟨hzU,hzZero⟩ := mem_filter.mp hzE
    refine mem_inter.mpr ⟨?_,hzU⟩
    by_contra hzJ
    have he := card_le_one.mp hOne z (mem_sdiff.mpr ⟨hzU,hzJ⟩) u (mem_sdiff.mpr ⟨huU,huJ⟩)
    subst z
    omega
  have hEgrade (x : Fin 67) (hx : x ∈ E) : bareDegree G x ≤ 8 := by
    obtain ⟨hxU,hx0⟩ := mem_filter.mp hx
    obtain ⟨hxH,hx8⟩ := mem_filter.mp hxU
    obtain ⟨hc,hr⟩ := ManyHigh.bare_row_cut (G := G) (H := H) x
    rw [hr] at hc
    omega
  have hPgrade (x : Fin 67) (hx : x ∈ P) : bareDegree G x ≤ 9 := by
    have hxU := (mem_inter.mp (mem_sdiff.mp hx).1).2
    obtain ⟨hxH,hx8⟩ := mem_filter.mp hxU
    have hc := rank_twelve_no_p_high_grade_cap ctx hH hAlpha hP hxH
    omega
  have hQgrade (x : Fin 67) (hx : x ∈ Q) : bareDegree G x ≤ 10 :=
    rank_twelve_no_p_six_global_grade_cap_round4 ctx hH hAlpha hP h6 x
  have hES := sum_le_sum hEgrade
  have hPS := sum_le_sum hPgrade
  have hQS := sum_le_sum hQgrade
  rw [sum_const,smul_eq_mul] at hES hPS hQS
  have hPE := sum_sdiff (f := bareDegree G) hET
  change (∑ x ∈ P, bareDegree G x) + (∑ x ∈ E, bareDegree G x) = ∑ x ∈ T, bareDegree G x at hPE
  have hQT := sum_sdiff (f := bareDegree G) hTS
  change (∑ x ∈ Q, bareDegree G x) + (∑ x ∈ T, bareDegree G x) = ∑ x ∈ S, bareDegree G x at hQT
  have hPC := card_sdiff_add_card_inter T E
  rw [inter_eq_right.mpr hET] at hPC
  change P.card + E.card = T.card at hPC
  have hQC := card_sdiff_add_card_inter S T
  rw [inter_eq_right.mpr hTS] at hQC
  change Q.card + T.card = S.card at hQC
  have hRawCap := ctx.raw_partition_bound J
  change (∑ x ∈ J, bareDegree G x) ≤ 5 * (J \ H).card + ∑ x ∈ S, bareDegree G x at hRawCap
  have hCut := card_sdiff_add_card_inter J H
  change (J \ H).card + S.card = J.card at hCut
  have hProf := rank_twelve_no_p_six_bare_mixed_terminal_profile_round4 ctx hH hAlpha hP h6 huH hu8 hvH huv hJ hLocal hJ12 hvJ hWidth hR (by change T.card ≤ 5; omega) hD
  have hNeed := hProf.2.2.1
  have hEq : H.filter (fun z => spokes G H z = 8 ∧ bareContacts G H z = 0) = E := by
    ext z
    simp [E,U,and_assoc]
  rw [hEq] at hIsoOne
  change E.card = 1 at hIsoOne
  change S.card = 7 at hWidth
  have hQ2 : Q.card = 2 := by omega
  have hQsum : (∑ x ∈ Q, bareDegree G x) = ∑ _x ∈ Q, (10 : ℕ) := by
    rw [sum_const,smul_eq_mul,hQ2]
    omega
  have hAllQ := (sum_eq_sum_iff_of_le hQgrade).mp hQsum
  have hQlow (x : Fin 67) (hx : x ∈ Q) : 1 ≤ 7 - spokes G H x := by
    have hxH := (mem_inter.mp (mem_sdiff.mp hx).1).2
    have hc := ctx.spokesCap x hxH
    have hg := hAllQ x hx
    have hNot7 : spokes G H x ≠ 7 := by
      intro hh
      exact rank_twelve_no_p_six_excludes_ten_seven_round4 ctx hH hAlpha hP h6 hxH hg hh
    have hNot8 : spokes G H x ≠ 8 := by
      intro hh
      have hc := rank_twelve_no_p_high_grade_cap ctx hH hAlpha hP hxH
      omega
    omega
  have hLowSum := sum_le_sum hQlow
  rw [sum_const,smul_eq_mul,hQ2] at hLowSum
  have hDefSub := sum_le_sum_of_subset_of_nonneg (f := fun x => 7 - spokes G H x)
    (show Q ⊆ S from sdiff_subset) (fun _ _ _ => Nat.zero_le _)
  have hDelta2 : (∑ x ∈ S, (7 - spokes G H x)) ≤ 2 := by
    change (∑ x ∈ S, (7 - spokes G H x)) + 8 ≤ 2 * T.card at hD
    omega
  have hDefEq : (∑ x ∈ Q, (1 : ℕ)) = ∑ x ∈ Q, (7 - spokes G H x) := by
    rw [sum_const,smul_eq_mul,hQ2]
    omega
  have hEachDef := (sum_eq_sum_iff_of_le hQlow).mp hDefEq
  intro x hx
  have hxQ : x ∈ Q := hx
  have hh := hEachDef x hxQ
  exact ⟨hAllQ x hxQ,by omega⟩

#print axioms rank_twelve_no_p_six_one_isolate_raw89_terminal_grades_round4
end Erdos151.Order67
