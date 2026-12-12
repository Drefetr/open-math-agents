import Order67ThirteenHighTwelveAfterIsolationHighGrade
import Order67ThirteenHighTwelveMarkedIsolation

/-! Bare mark isolation gives the grade-ten cap at four or five marks. -/
namespace Erdos151.Order67.AfterIsolation

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open LocalEndpoint (gen03_isolated_high_grade_restriction gen03_marks_bare_isolated)
open TwelveHighUpper (eightTenHighs)
open scoped Classical

theorem four_or_five_marks_grade_cap_of_pointwise
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hFour : 4 ≤ (H.filter fun u => spokes G H u = 8).card)
    (hFive : (H.filter fun u => spokes G H u = 8).card ≤ 5)
    (hGrade : ∀ u ∈ H, bareDegree G u ≤ 9 + (7 - spokes G H u)) :
    ∀ x, bareDegree G x ≤ 10 := by
  have hIso := gen03_marks_bare_isolated ctx hH hAlpha hP hFive hGrade
  intro x
  by_cases hxH : x ∈ H
  · by_contra! h
    have hm := (gen03_isolated_high_grade_restriction ctx hH hAlpha hP hIso hxH (by omega)).2
    omega
  · exact (ctx.lowGrade x hxH).trans (by decide)

#print axioms four_or_five_marks_grade_cap_of_pointwise
end Erdos151.Order67.AfterIsolation
