import Order67TenHighGradeSevenSmall
import Order67TenHighGradeSixFinish
import Order67TenHighNineEight

/-! Close the ordinary independence-nine case with exactly ten highs. -/
namespace Erdos151.Order67.TenHighThirteen

open Finset SimpleGraph

open Classical in
theorem Context.nine_impossible {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (c : Context G H) (hAlpha : G.indepNum = 9) : False := by
  have hSpoke := six_low_spokes_at_independence_nine_of_at_most_ten_highs
    c.fourFree c.no14 c.ten.le hAlpha c.lowGrade
  have hGrade (v : Fin 67) (_ : v ∈ H) : bareDegree G v ≤ 7 :=
    c.nine_bare_grade_le_seven hAlpha v
  exact c.nine_impossible_of_bare_grade_le_six hAlpha
    (fun _ hv => c.nine_bare_grade_le_six_of_bare_grade_le_seven hAlpha hGrade hSpoke hv)

#print axioms Context.nine_impossible

end Erdos151.Order67.TenHighThirteen
