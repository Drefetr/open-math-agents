import Order67ThirteenHighTwelveNoPSixNoGradeElevenRound4

/-! The six-mark setup has global bare-degree cap ten. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open Classical in
theorem rank_twelve_no_p_six_global_grade_cap_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h6 : (H.filter fun y => spokes G H y = 8).card = 6) :
    ∀ x, bareDegree G x ≤ 10 := by
  intro x
  by_cases hx : x ∈ H
  · have hh := (bare_degree_le_independence_number G x).trans_eq hAlpha
    have hn11 : bareDegree G x ≠ 11 := fun h => rank_twelve_no_p_six_excludes_grade_eleven_round4 ctx hH hAlpha hP h6 hx h
    have hn12 : bareDegree G x ≠ 12 := fun h => rank_twelve_no_p_six_excludes_grade_twelve_round4 ctx hH hAlpha hP h6 hx h
    omega
  · have hh := ctx.lowGrade x hx
    omega

#print axioms rank_twelve_no_p_six_global_grade_cap_round4
end Erdos151.Order67
