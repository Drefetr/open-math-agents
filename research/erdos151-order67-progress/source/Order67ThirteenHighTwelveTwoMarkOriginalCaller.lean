import Order67ThirteenHighTwelveTwoMarkFullFinish
import Order67ThirteenHighTwelveMarkedIsolation
import Order67ThirteenHighTwelveAfterIsolationEquality

namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

/-- The genuine two-mark graph excludes (10,6), under the explicit pointwise
Section 2 grade bound. -/
theorem two_marks_original_no_ten_six
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hm : (H.filter fun u => spokes G H u = 8).card = 2)
    (hGrade : ∀ u ∈ H, bareDegree G u ≤ 9 + (7 - spokes G H u))
    {x : Fin 67} (hxH : x ∈ H) (hx10 : bareDegree G x = 10) (hx6 : spokes G H x = 6) : False := by
  have hIso := LocalEndpoint.gen03_marks_bare_isolated ctx hH hAlpha hP (by omega) hGrade
  have hTight : ∀ u ∈ H, spokes G H u ≠ 8 →
      bareDegree G u = 9 + (7 - spokes G H u) → spokes G H u = 6 ∨ spokes G H u = 7 := by
    intro u hu _ heq
    rcases LocalEndpoint.gen03_isolated_grade_equality_boundary ctx hH hAlpha hP (by omega) hIso hGrade hu heq with h | h
    · exact Or.inr h.2
    · exact Or.inl h.2
  exact two_marks_no_ten_six ctx hH hAlpha hP hIso hm hGrade hTight hxH hx10 hx6

#print axioms two_marks_original_no_ten_six
end Erdos151.Order67.AfterIsolation
