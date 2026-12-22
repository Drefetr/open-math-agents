import Order67ThirteenHighNineSpokesOneAssembly
import Order67ThirteenHighNineGradeSevenSpokesFourClose
import Order67ThirteenHighNineGradeSevenSpokesFour
import Order67ThirteenHighNineGradeSevenSpokesFiveNoEnlargement

/-!
# The unconditional thirteen-high, ordinary-independence-nine branch

The `t <= 2` case is excluded in
`Order67ThirteenHighNineGradeSevenSpokesFiveNoEnlargement`, and the successive
spoke reductions

* `t <= 4 -> t <= 3` (`SpokesFour`),
* `t <= 3 -> t <= 2` (`SpokesFourClose`),
* `t <= 2 -> t <= 1` (`SpokesTwo`)

remove every grade-seven high.  The remaining grade-six case is closed by
`thirteen_nine_impossible_of_spokes_one`.  This module assembles the chain into
the unconditional safe-fourteen theorem at thirteen highs and ordinary
independence nine.
-/

namespace Erdos151.Order67

open Finset SimpleGraph ElevenHighThirteen

open Classical in
theorem safe_fourteen_of_thirteen_highs_of_independence_nine
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4)
    (hHigh : highCount G = 13) (hAlpha : G.indepNum = 9) :
    ∃ S, 14 ≤ S.card ∧ Safe G S := by
  by_contra hNoSafe
  have hNo14 (S : Finset (Fin 67)) (hSafe : Safe G S) : S.card ≤ 13 := by
    by_contra! hLarge
    exact hNoSafe ⟨S, by omega, hSafe⟩
  let H := (univ : Finset (Fin 67)).filter fun v => 6 ≤ bareDegree G v
  have hH13 : H.card = 13 := hHigh
  have hHighGrade (v : Fin 67) (hv : v ∈ H) : 6 ≤ bareDegree G v := (mem_filter.mp hv).2
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! hLarge
    exact hv (mem_filter.mpr ⟨mem_univ _, hLarge⟩)
  have hSpokes (v : Fin 67) (hv : v ∈ H) : spokes G H v ≤ 6 :=
    nine_spokes_le_six_of_eleven_to_fourteen_highs hG hNo14 (by rw [hH13]; decide)
      (by rw [hH13]; decide) hAlpha hLow hv
  have hGrade8 (v : Fin 67) (hv : v ∈ H) : bareDegree G v ≤ 8 :=
    nine_bare_grade_le_eight_of_at_most_fourteen_highs hG hNo14
      (by rw [hH13]; decide) hAlpha hLow hSpokes hv
  have hGrade7 (v : Fin 67) (hv : v ∈ H) : bareDegree G v ≤ 7 :=
    nine_grade_le_seven_of_thirteen_highs hG hNo14 hH13 hAlpha hHighGrade hLow
      hSpokes hGrade8 v hv
  have hSpokesFour (v : Fin 67) (hv : v ∈ H) (hv7 : bareDegree G v = 7) :
      spokes G H v ≤ 4 :=
    thirteen_nine_grade_seven_spokes_le_four hG hNo14 hH13 hAlpha hLow hSpokes hGrade7 hv hv7
  have hSpokesThree (v : Fin 67) (hv : v ∈ H) (hv7 : bareDegree G v = 7) :
      spokes G H v ≤ 3 :=
    thirteen_nine_grade_seven_spokes_le_three hG hNo14 hH13 hAlpha hLow hSpokes hGrade7
      hSpokesFour hv hv7
  have hSpokesTwo (v : Fin 67) (hv : v ∈ H) (hv7 : bareDegree G v = 7) :
      spokes G H v ≤ 2 :=
    thirteen_nine_grade_seven_spokes_le_two hG hNo14 hH13 hAlpha hLow hSpokes hGrade7
      hSpokesThree hv hv7
  have hSpokesOne (v : Fin 67) (hv : v ∈ H) (hv7 : bareDegree G v = 7) :
      spokes G H v ≤ 1 :=
    thirteen_nine_grade_seven_spokes_le_one hG hNo14 hH13 hAlpha hLow hSpokes hGrade7
      hSpokesTwo hv hv7
  exact thirteen_nine_impossible_of_spokes_one hG hNo14 hH13 hAlpha hHighGrade hLow hSpokes
    hSpokesOne

#print axioms safe_fourteen_of_thirteen_highs_of_independence_nine

end Erdos151.Order67
