import Order67ElevenHighThirteenAfterNine
import Order67TenHighGradeSevenSmall

/-! Remove grade seven from the eleven-high independence-nine case. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph

open Classical in
theorem Context.nine_bare_grade_le_six_of_bare_grade_le_seven
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} (c : Context G H)
    (hAlpha : G.indepNum = 9)
    (hSpoke : ∀ v ∈ H, spokes G H v ≤ 6)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 7)
    {u : Fin 67} (hu : u ∈ H) : bareDegree G u ≤ 6 := by
  have hHigh : H.card ≤ 11 := c.eleven.le
  have hMin (v : Fin 67) (hv : v ∈ H) (hv7 : bareDegree G v = 7) :
      57 ≤ (lows H).card + bareContacts G H v := by
    have hSplit := bare_grade_spoke_split (G := G) (H := H) v
    have hCap := hSpoke v hv
    rw [c.low_size]
    omega
  have hSeven (v : Fin 67) (hv : v ∈ H) (hv7 : bareDegree G v = 7) :
      spokes G H v ≤ 3 :=
    TenHighThirteen.nine_grade_seven_spokes_le_three_of_at_most_eleven
      c.fourFree c.no14 hHigh c.lowGrade c.degree hAlpha hGrade hMin hv hv7
  by_contra! hBad
  have hu7 : bareDegree G u = 7 := by have := hGrade u hu; omega
  exact TenHighThirteen.grade_seven_impossible_of_nine_excess_le_two c.fourFree c.degree hAlpha
    (fun _ hI hI9 => TenHighThirteen.nine_excess_le_two_of_three_spoke_grade_seven_of_at_most_eleven
      c.fourFree c.no14 hHigh c.lowGrade hAlpha hGrade hSpoke hSeven hI hI9)
    hu7

#print axioms Context.nine_bare_grade_le_six_of_bare_grade_le_seven

end Erdos151.Order67.ElevenHighThirteen
