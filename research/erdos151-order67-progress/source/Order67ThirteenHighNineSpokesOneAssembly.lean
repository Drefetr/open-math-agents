import Order67ThirteenHighNineGradeSevenSpokesOne
import Order67ThirteenHighNineGradeEightComplete
import Order67ManyHighNineGradeNine
import Order67ElevenHighNineGradeSix

/-!
# Assembling the thirteen-high independence-nine reduction

Reference: `Erdos 151 Order 67 Proof.md`, lines 3300-3326.

Once every grade-seven high has at most one low bare spoke, the grade-eight
closure `nine_grade_le_seven_of_thirteen_highs`, the budget reduction
`thirteen_nine_bare_grade_le_six_of_spokes_le_one`, and the bare-degree-six
terminal `nine_impossible_of_bare_grade_le_six_of_at_most_fourteen_highs` close
the whole thirteen-high, ordinary-independence-nine branch.

Thus the only missing input for `safe_fourteen_of_thirteen_highs_of_independence_nine`
is the single spoke bound `thirteen_nine_grade_seven_spokes_le_one`.
-/

namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- At thirteen highs and ordinary independence nine, a uniform one-spoke bound
at grade-seven highs is impossible. -/
theorem thirteen_nine_impossible_of_spokes_one
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hH : H.card = 13)
    (hAlpha : G.indepNum = 9)
    (hHigh : ∀ v ∈ H, 6 ≤ bareDegree G v) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    (hSevenSpoke : ∀ v ∈ H, bareDegree G v = 7 → spokes G H v ≤ 1) : False := by
  have hGrade8 (v : Fin 67) (hv : v ∈ H) : bareDegree G v ≤ 8 :=
    nine_bare_grade_le_eight_of_at_most_fourteen_highs hG hNo14 (by omega) hAlpha hLow hSpokes hv
  have hGrade7 (v : Fin 67) (hv : v ∈ H) : bareDegree G v ≤ 7 :=
    nine_grade_le_seven_of_thirteen_highs hG hNo14 hH hAlpha hHigh hLow hSpokes hGrade8 v hv
  have hSix (v : Fin 67) (hv : v ∈ H) : bareDegree G v ≤ 6 :=
    thirteen_nine_bare_grade_le_six_of_spokes_le_one hG hNo14 hH hAlpha hLow hSpokes hGrade7
      (fun w hw hw7 => hSevenSpoke w hw hw7) v hv
  exact nine_impossible_of_bare_grade_le_six_of_at_most_fourteen_highs hG hNo14
    (hH.le.trans (by decide)) hAlpha hHigh hLow hSix

#print axioms thirteen_nine_impossible_of_spokes_one

open Classical in
/-- The unconditional safe-fourteen conclusion at thirteen highs and ordinary
independence nine, conditional only on the one-spoke grade-seven bound. -/
theorem safe_fourteen_of_thirteen_highs_of_independence_nine_of_spokes_one
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4)
    (hHigh : highCount G = 13) (hAlpha : G.indepNum = 9)
    (hSevenSpoke : ∀ v : Fin 67, 6 ≤ bareDegree G v →
      spokes G ((univ : Finset (Fin 67)).filter fun w => 6 ≤ bareDegree G w) v ≤ 1) :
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
  exact thirteen_nine_impossible_of_spokes_one hG hNo14 hH13 hAlpha hHighGrade hLow hSpokes
    (fun v hv _ => by
      have hv6 : 6 ≤ bareDegree G v := (mem_filter.mp hv).2
      simpa [H] using hSevenSpoke v hv6)

#print axioms safe_fourteen_of_thirteen_highs_of_independence_nine_of_spokes_one

end Erdos151.Order67.ElevenHighThirteen
