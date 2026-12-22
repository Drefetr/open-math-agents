import Order67ElevenHighTenGradeBounds
import Order67ElevenHighTenSevenNeighbor
import Order67ElevenHighTenSixSpokes

/-! Assemble the six-spoke cap and grade-nine reduction at independence ten. -/
namespace Erdos151.Order67.ElevenHighThirteen

open SimpleGraph

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem Context.ten_bare_grade_le_nine (c : Context G H) (hAlpha : G.indepNum = 10)
    {u : Fin 67} (hu : u ∈ H) : bareDegree G u ≤ 9 :=
  c.ten_bare_grade_le_nine_of_spokes_le_seven hAlpha
    (fun _ hv => c.ten_spokes_at_most_seven hAlpha hv)
    (fun _ hv => c.ten_grade_add_spokes_le_fifteen hAlpha hv)
    (fun _ _ hv => c.ten_ordinary_degree_le_eleven_of_grade_ge_nine hAlpha hv) hu

theorem Context.ten_no_six_spoke_grade_nine (c : Context G H) (hAlpha : G.indepNum = 10)
    {u : Fin 67} (hu : u ∈ H) (hu9 : bareDegree G u = 9) : spokes G H u ≠ 6 :=
  c.ten_grade_nine_spokes_ne_six hAlpha
    (fun _ hv => c.ten_spokes_at_most_seven hAlpha hv)
    (fun _ hv => c.ten_bare_grade_le_nine hAlpha hv)
    (fun _ hv => c.ten_grade_add_spokes_le_fifteen hAlpha hv)
    (fun _ hv _ hw hv7 hw9 =>
      c.ten_no_seven_spoke_bare_to_grade_nine_or_more hAlpha
        (fun _ hx => c.ten_grade_add_spokes_le_fifteen hAlpha hx)
        (fun _ _ hx9 => c.ten_ordinary_degree_le_eleven_of_grade_ge_nine hAlpha hx9)
        hv hw hv7 hw9.ge) hu hu9

theorem Context.ten_spokes_at_most_six (c : Context G H) (hAlpha : G.indepNum = 10)
    {u : Fin 67} (hu : u ∈ H) : spokes G H u ≤ 6 :=
  c.ten_spokes_at_most_six_of_grade_bounds hAlpha
    (fun _ hv => c.ten_spokes_at_most_seven hAlpha hv)
    (fun _ hv => c.ten_bare_grade_le_nine hAlpha hv)
    (fun _ hv => c.ten_grade_add_spokes_le_fifteen hAlpha hv)
    (fun _ hv hv9 => c.ten_no_six_spoke_grade_nine hAlpha hv hv9) hu

#print axioms Context.ten_bare_grade_le_nine
#print axioms Context.ten_spokes_at_most_six

end Erdos151.Order67.ElevenHighThirteen
