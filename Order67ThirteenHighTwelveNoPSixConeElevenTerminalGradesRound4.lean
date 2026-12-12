import Order67ThirteenHighTwelveNoPSixConeElevenTwoMarksRound4

/-! The saturated eleven terminal has two degree-nine marks and three ten-seven highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open Classical in
theorem rank_twelve_no_p_six_cone_eleven_terminal_grades_round4
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h6 : (H.filter fun y => spokes G H y = 8).card = 6)
    (hJ11 : J.card = 11) (hS5 : (J ∩ H).card = 5)
    (hK2 : (J ∩ H.filter (fun y => spokes G H y = 8)).card = 2)
    (hRaw : (∑ x ∈ J, bareDegree G x) = 78)
    (hD : (∑ x ∈ J ∩ H, (7 - spokes G H x)) = 0) :
    let U := H.filter fun y => spokes G H y = 8
    (∀ x ∈ J ∩ U, bareDegree G x = 9) ∧
    (∀ x ∈ (J ∩ H) \ (J ∩ U), bareDegree G x = 10 ∧ spokes G H x = 7) := by
  intro U
  let S := J ∩ H
  let T := J ∩ U
  let E := S \ T
  have hTS : T ⊆ S := inter_subset_inter_left (filter_subset _ _)
  have hT (x : Fin 67) (hx : x ∈ T) : bareDegree G x ≤ 9 := by
    obtain ⟨hxH,hx8⟩ := mem_filter.mp (mem_inter.mp hx).2
    have hh := rank_twelve_no_p_high_grade_cap ctx hH hAlpha hP hxH
    omega
  have hE (x : Fin 67) (hx : x ∈ E) : bareDegree G x ≤ 10 := by
    have hxH := (mem_inter.mp (mem_sdiff.mp hx).1).2
    have hh := (bare_degree_le_independence_number G x).trans_eq hAlpha
    have hn11 : bareDegree G x ≠ 11 := fun h => rank_twelve_no_p_six_excludes_grade_eleven_round4 ctx hH hAlpha hP h6 hxH h
    have hn12 : bareDegree G x ≠ 12 := fun h => rank_twelve_no_p_six_excludes_grade_twelve_round4 ctx hH hAlpha hP h6 hxH h
    omega
  have h1 := sum_le_sum (s := T) hT
  have h2 := sum_le_sum (s := E) hE
  rw [sum_const,smul_eq_mul] at h1 h2
  change S.card = 5 at hS5
  change T.card = 2 at hK2
  have hEC : E.card = 3 := by
    change (S \ T).card = 3
    rw [card_sdiff_of_subset hTS,hS5,hK2]
  have hPart := sum_sdiff (f := bareDegree G) hTS
  change (∑ x ∈ E, bareDegree G x) + (∑ x ∈ T, bareDegree G x) = ∑ x ∈ S, bareDegree G x at hPart
  have hB := ctx.raw_partition_bound J
  change (∑ x ∈ J, bareDegree G x) ≤ 5 * (J \ H).card + ∑ x ∈ S, bareDegree G x at hB
  have hCut := card_sdiff_add_card_inter J H
  change (J \ H).card + S.card = J.card at hCut
  have htEq : (∑ x ∈ T, bareDegree G x) = ∑ _x ∈ T, (9 : ℕ) := by
    rw [sum_const,smul_eq_mul,hK2]
    omega
  have heEq : (∑ x ∈ E, bareDegree G x) = ∑ _x ∈ E, (10 : ℕ) := by
    rw [sum_const,smul_eq_mul,hEC]
    omega
  have htAll := (sum_eq_sum_iff_of_le hT).mp htEq
  have heAll := (sum_eq_sum_iff_of_le hE).mp heEq
  refine ⟨htAll,?_⟩
  intro x hx
  have hd := single_le_sum (s := S) (f := fun x => 7 - spokes G H x) (fun _ _ => Nat.zero_le _) (mem_sdiff.mp hx).1
  change (∑ x ∈ S, (7 - spokes G H x)) = 0 at hD
  have hxS := (mem_sdiff.mp hx).1
  have hxH := (mem_inter.mp hxS).2
  have hc := ctx.spokesCap x hxH
  have hxNot8 : spokes G H x ≠ 8 := by
    intro hh
    exact (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨(mem_inter.mp hxS).1,mem_filter.mpr ⟨hxH,hh⟩⟩)
  exact ⟨heAll x hx,by omega⟩

#print axioms rank_twelve_no_p_six_cone_eleven_terminal_grades_round4
end Erdos151.Order67
