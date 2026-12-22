import Order67ThirteenHighElevenOneNoA

/-! The grade-eight deficit envelope after exclusion of (9,7) highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_eleven_one_eight_pointwise_eight_deficit
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hOne : (isolates G H).card = 1)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 10)
    (hTen : ∀ x ∈ H, bareDegree G x = 10 → spokes G H x ≤ 5) (hx : x ∈ H) :
    bareDegree G x ≤ 8 + (7 - spokes G H x) := by
  have hg := hGrade x hx
  have hc := c.spokesCap x hx
  by_cases h8 : spokes G H x = 8
  · have hIso := rank_eleven_one_eight_high_isolation c hH hAlpha hOne
    rw [rank_eleven_isolated_high_grade_eight hIso (mem_filter.mpr ⟨hx,h8⟩)]
    omega
  by_cases h10 : bareDegree G x = 10
  · have := hTen x hx h10
    omega
  by_cases h7 : spokes G H x = 7
  · by_contra! h
    exact rank_eleven_one_eight_no_a_of_grade_caps c hH hAlpha hOne hGrade hTen hx (by omega) h7
  omega

open Classical in
theorem rank_eleven_one_eight_raw_eight_deficit
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hOne : (isolates G H).card = 1)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 10)
    (hTen : ∀ x ∈ H, bareDegree G x = 10 → spokes G H x ≤ 5) :
    (∑ x ∈ J, bareDegree G x) ≤ 5 * J.card + 3 * (J ∩ H).card + sevenDeficit G H J := by
  have hh := sum_le_sum (s := J ∩ H) (fun x hx =>
    rank_eleven_one_eight_pointwise_eight_deficit c hH hAlpha hOne hGrade hTen (mem_inter.mp hx).2)
  rw [sum_add_distrib,sum_const,smul_eq_mul] at hh
  change _ ≤ (J ∩ H).card * 8 + sevenDeficit G H J at hh
  have hLo := sum_le_sum (s := J \ H) (g := fun _ => 5) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul] at hLo
  have hSum := sum_sdiff (f := bareDegree G) (inter_subset_left : J ∩ H ⊆ J)
  rw [sdiff_inter_self_left] at hSum
  have hCards := card_sdiff_add_card_inter J H
  omega

#print axioms rank_eleven_one_eight_raw_eight_deficit
end Erdos151.Order67
