import Order67ThirteenHighTwelveNoPSixTenSevenImpossibleRound4
import Order67ThirteenHighTwelveNoPSixGlobalGradeCapRound4

/-! Seven-spoke highs have grade at most nine after excluding the ten-seven type. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open Classical in
theorem rank_twelve_no_p_six_seven_spoke_grade_cap_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h6 : (H.filter fun y => spokes G H y = 8).card = 6) :
    ∀ x ∈ H, spokes G H x = 7 → bareDegree G x ≤ 9 := by
  intro x hx hc
  have hg := rank_twelve_no_p_six_global_grade_cap_round4 ctx hH hAlpha hP h6 x
  by_contra! hn
  have hx10 : bareDegree G x = 10 := by omega
  exact rank_twelve_no_p_six_excludes_ten_seven_round4 ctx hH hAlpha hP h6 hx hx10 hc

open Classical in
theorem rank_twelve_no_p_six_deficit_grade_cap_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h6 : (H.filter fun y => spokes G H y = 8).card = 6) :
    ∀ x ∈ H, bareDegree G x ≤ 9 + (7 - spokes G H x) := by
  intro x hx
  have hc := ctx.spokesCap x hx
  have hg := rank_twelve_no_p_six_global_grade_cap_round4 ctx hH hAlpha hP h6 x
  by_cases h7 : spokes G H x = 7
  · have hh := rank_twelve_no_p_six_seven_spoke_grade_cap_round4 ctx hH hAlpha hP h6 x hx h7
    omega
  by_cases h8 : spokes G H x = 8
  · have hh := rank_twelve_no_p_high_grade_cap ctx hH hAlpha hP hx
    omega
  · omega

#print axioms rank_twelve_no_p_six_seven_spoke_grade_cap_round4
#print axioms rank_twelve_no_p_six_deficit_grade_cap_round4
end Erdos151.Order67
