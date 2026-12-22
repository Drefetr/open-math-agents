import Order67ThirteenHighElevenThreeNoTenFive

/-! Bare grade ten costs a strict unit in the three-isolate raw deficit bound. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_eleven_three_eights_pointwise_eight_deficit
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hThree : (isolates G H).card = 3) {x : Fin 67} (hx : x ∈ H) :
    bareDegree G x + (if bareDegree G x = 10 then 1 else 0) ≤ 8 + (7 - spokes G H x) := by
  by_cases h10 : bareDegree G x = 10
  · have h4 := rank_eleven_three_eights_grade_ten_spokes_le_four c hH hAlpha hThree hx h10
    rw [if_pos h10,h10]
    omega
  rw [if_neg h10,add_zero]
  have h11 := rank_eleven_three_eights_no_bare_degree_eleven c hH hAlpha hThree hx
  have hb := (bare_degree_le_independence_number G x).trans_eq hAlpha
  have hs := c.spokesCap x hx
  by_cases h8 : spokes G H x = 8
  · have hIso := rank_eleven_three_eights_high_isolation c hH hAlpha hThree
    have hg := rank_eleven_isolated_high_grade_eight hIso (mem_filter.mpr ⟨hx,h8⟩)
    omega
  by_cases h7 : spokes G H x = 7
  · have hg := rank_eleven_three_eights_seven_spoke_grade_le_eight c hH hAlpha hThree hx h7
    omega
  omega

open Classical in
theorem rank_eleven_three_eights_raw_eight_deficit
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hThree : (isolates G H).card = 3) :
    (∑ x ∈ I, bareDegree G x) + ((I ∩ H).filter fun x => bareDegree G x = 10).card ≤
      5 * I.card + 3 * (I ∩ H).card + sevenDeficit G H I := by
  have hHi := sum_le_sum (s := I ∩ H) (fun x hx =>
    rank_eleven_three_eights_pointwise_eight_deficit c hH hAlpha hThree (mem_inter.mp hx).2)
  rw [sum_add_distrib,sum_add_distrib,←sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one] at hHi
  have hLo := sum_le_sum (s := I \ H) (g := fun _ => 5)
    (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul] at hLo
  have hPart := sum_sdiff (f := bareDegree G) (inter_subset_left : I ∩ H ⊆ I)
  rw [sdiff_inter_self_left] at hPart
  have hCards := card_sdiff_add_card_inter I H
  change _ ≤ (I ∩ H).card * 8 + sevenDeficit G H I at hHi
  omega

#print axioms rank_eleven_three_eights_pointwise_eight_deficit
#print axioms rank_eleven_three_eights_raw_eight_deficit
end Erdos151.Order67
