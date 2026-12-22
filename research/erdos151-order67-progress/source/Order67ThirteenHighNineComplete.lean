import Order67ThirteenHighNineGradeEightComplete
import Order67ManyHighNineReduction
import Order67ManyHighNineGradeNine

/-!
# Reducing thirteen highs at ordinary independence nine to the grade-seven case

`Order67ThirteenHighNineGradeEightComplete` excludes bare degree eight at
thirteen highs, and `Order67ManyHighNineReduction` guarantees some high of bare
degree at least seven.  Hence the only remaining grade at thirteen highs is bare
degree seven.

This module records the assembly:

* `thirteen_nine_bare_grade_le_seven` — no high has bare degree eight;
* `safe_fourteen_of_thirteen_highs_of_independence_nine_of_no_seven` — the
  complete closure once bare degree seven is excluded.
-/
namespace Erdos151.Order67

open Finset SimpleGraph ElevenHighThirteen

open Classical in
/-- At thirteen highs and ordinary independence nine, every high has bare degree
at most seven. -/
theorem thirteen_nine_bare_grade_le_seven {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hH : (univ.filter fun v => 6 ≤ bareDegree G v).card = 13)
    (hAlpha : G.indepNum = 9)
    (hHigh : ∀ v ∈ (univ.filter fun v => 6 ≤ bareDegree G v), 6 ≤ bareDegree G v)
    (hLow : ∀ v ∉ (univ.filter fun v => 6 ≤ bareDegree G v), bareDegree G v ≤ 5) :
    ∀ v ∈ (univ.filter fun v => 6 ≤ bareDegree G v), bareDegree G v ≤ 7 := by
  let H := (univ : Finset (Fin 67)).filter fun v => 6 ≤ bareDegree G v
  have hH13 : H.card = 13 := hH
  have hHMin : 11 ≤ H.card := by omega
  have hHMax : H.card ≤ 14 := by omega
  have hSpokes (v : Fin 67) (hv : v ∈ H) : spokes G H v ≤ 6 :=
    nine_spokes_le_six_of_eleven_to_fourteen_highs hG hNo14 hHMin hHMax hAlpha hLow hv
  have hGrade (v : Fin 67) (hv : v ∈ H) : bareDegree G v ≤ 8 :=
    nine_bare_grade_le_eight_of_at_most_fourteen_highs hG hNo14 hHMax hAlpha hLow hSpokes hv
  exact nine_grade_le_seven_of_thirteen_highs hG hNo14 hH13 hAlpha
    (by simpa [H] using hHigh) (by simpa [H] using hLow) hSpokes hGrade

#print axioms thirteen_nine_bare_grade_le_seven

open Classical in
/-- If no vertex has bare degree seven, then no-safe-fourteen fails at thirteen
highs and ordinary independence nine. -/
theorem safe_fourteen_of_thirteen_highs_of_independence_nine_of_no_seven
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4)
    (hHigh : highCount G = 13) (hAlpha : G.indepNum = 9)
    (hNoSeven : ∀ v : Fin 67, 6 ≤ bareDegree G v → bareDegree G v ≠ 7) :
    ∃ S, 14 ≤ S.card ∧ Safe G S := by
  by_contra hNoSafe
  have hNo14 (S : Finset (Fin 67)) (hSafe : Safe G S) : S.card ≤ 13 := by
    by_contra! hLarge
    exact hNoSafe ⟨S, by omega, hSafe⟩
  let H := (univ : Finset (Fin 67)).filter fun v => 6 ≤ bareDegree G v
  have hH13 : H.card = 13 := hHigh
  have hHMin : 11 ≤ H.card := by omega
  have hHMax : H.card ≤ 14 := by omega
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! hLarge
    exact hv (mem_filter.mpr ⟨mem_univ _, hLarge⟩)
  have hHighGrade (v : Fin 67) (hv : v ∈ H) : 6 ≤ bareDegree G v := (mem_filter.mp hv).2
  obtain ⟨hUni, v, hv, hv7⟩ :=
    nine_high_degree_reduction_of_eleven_to_fourteen_highs hG hNo14 hHMin hHMax hAlpha
  have hSpokes (w : Fin 67) (hw : w ∈ H) : spokes G H w ≤ 6 := (hUni w hw).2.1
  have hGrade (w : Fin 67) (hw : w ∈ H) : bareDegree G w ≤ 8 := (hUni w hw).1
  have hSeven (w : Fin 67) (hw : w ∈ H) : bareDegree G w ≤ 7 :=
    nine_grade_le_seven_of_thirteen_highs hG hNo14 hH13 hAlpha hHighGrade hLow
      hSpokes hGrade w hw
  have hvEq : bareDegree G v = 7 := by have := hSeven v hv; omega
  exact hNoSeven v (hHighGrade v hv) hvEq

#print axioms safe_fourteen_of_thirteen_highs_of_independence_nine_of_no_seven

end Erdos151.Order67
