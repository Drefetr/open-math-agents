import Order67TenHighTenSpokes
import Order67TenHighSevenSpokeExit

/-! The six-spoke cap at ten highs and ordinary independence ten. -/
namespace Erdos151.Order67.TenHighThirteen

open SimpleGraph

theorem Context.ten_spokes_at_most_six {G : SimpleGraph (Fin 67)}
    {H : Finset (Fin 67)} (c : Context G H) (hAlpha : G.indepNum = 10)
    {u : Fin 67} (hu : u ∈ H) : spokes G H u ≤ 6 := by
  have hAlphaUpper : G.indepNum ≤ 11 := by omega
  have hSpoke (v : Fin 67) (hv : v ∈ H) : spokes G H v ≤ 7 :=
    c.ten_spokes_at_most_seven hAlpha hv
  have hGrade (v : Fin 67) (_ : v ∈ H) : bareDegree G v ≤ 10 :=
    (bare_degree_le_independence_number G v).trans_eq hAlpha
  have hSevenInitial (v : Fin 67) (hv : v ∈ H) (hv7 : spokes G H v = 7) :
      bareDegree G v ≤ 9 := by
    have hTen := hGrade v hv
    by_contra! hLarge
    have hv10 : bareDegree G v = 10 := by omega
    have := c.ten_grade_ten_spokes_at_most_five hAlpha hv10
    omega
  have hSeven (v : Fin 67) (hv : v ∈ H) (hv7 : spokes G H v = 7) :
      bareDegree G v ≤ 8 :=
    c.seven_spokes_grade_le_eight_at_most_eleven hAlphaUpper hSpoke hGrade hSevenInitial hv hv7
  have hTen (v : Fin 67) (hv : v ∈ H) (hv10 : bareDegree G v = 10) :
      spokes G H v ≤ 4 :=
    c.grade_ten_spokes_le_four_at_most_eleven hAlphaUpper hSpoke hGrade hSeven hv hv10
  exact c.seven_spokes_excluded_at_most_eleven hAlphaUpper hSpoke hGrade hSeven hTen hu

#print axioms Context.ten_spokes_at_most_six

end Erdos151.Order67.TenHighThirteen
