import Order67ThirteenHighNineSpokesOneAssembly
import Order67ThirteenHighNineGradeSevenSpokesTwo

/-!
# Closing thirteen highs at independence nine from the `t = 4` bound

This module wires the verified grade-seven spoke reductions into the final
assembly.  The only remaining mathematical input is a uniform two-spoke bound at
grade-seven highs, i.e. the exclusion of the reference's `t = 4` case.  Once that
bound is available, `thirteen_nine_grade_seven_spokes_le_one` upgrades it to the
one-spoke hypothesis of
`safe_fourteen_of_thirteen_highs_of_independence_nine_of_spokes_one`.
-/

namespace Erdos151.Order67

open Finset SimpleGraph ElevenHighThirteen

open Classical in
/-- If every grade-seven high of thirteen highs has at most two low bare spokes,
then a safe fourteen-set exists at ordinary independence nine. -/
theorem safe_fourteen_of_thirteen_highs_of_independence_nine_of_spokes_two
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4)
    (hHigh : highCount G = 13) (hAlpha : G.indepNum = 9)
    (hTwo : ∀ v : Fin 67, 6 ≤ bareDegree G v →
      spokes G ((univ : Finset (Fin 67)).filter fun w => 6 ≤ bareDegree G w) v ≤ 2) :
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
  exact thirteen_nine_impossible_of_spokes_one hG hNo14 hH13 hAlpha hHighGrade hLow hSpokes
    (fun v hv hv7 =>
      thirteen_nine_grade_seven_spokes_le_one hG hNo14 hH13 hAlpha hLow hSpokes hGrade7
        (fun w hw hw7 => by
          have hw6 : 6 ≤ bareDegree G w := (mem_filter.mp hw).2
          simpa [H] using hTwo w hw6)
        (u := v) hv hv7)

#print axioms safe_fourteen_of_thirteen_highs_of_independence_nine_of_spokes_two

end Erdos151.Order67
