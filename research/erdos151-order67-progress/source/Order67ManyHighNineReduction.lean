import Order67ElevenHighNineGradeSix
import Order67ElevenHighNineInitial
import Order67ManyHighNineEightSix
import Order67ManyHighNineGradeNine

/-! Graph-level restrictions on the high degrees at ordinary independence nine. -/
namespace Erdos151.Order67

open Finset SimpleGraph ElevenHighThirteen

open Classical in
/-- A no-safe-fourteen graph at independence nine with eleven through fourteen
highs has maximum bare degree seven or eight, and no six-spoke grade-eight high. -/
theorem nine_high_degree_reduction_of_eleven_to_fourteen_highs
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hHMin : 11 ≤ highCount G) (hHMax : highCount G ≤ 14) (hAlpha : G.indepNum = 9) :
    let H := univ.filter fun v => 6 ≤ bareDegree G v
    (∀ v ∈ H, bareDegree G v ≤ 8 ∧ spokes G H v ≤ 6 ∧
      (bareDegree G v = 8 → spokes G H v ≤ 5)) ∧
    ∃ v ∈ H, 7 ≤ bareDegree G v := by
  let H := (univ : Finset (Fin 67)).filter fun v => 6 ≤ bareDegree G v
  change (∀ v ∈ H, bareDegree G v ≤ 8 ∧ spokes G H v ≤ 6 ∧
    (bareDegree G v = 8 → spokes G H v ≤ 5)) ∧ ∃ v ∈ H, 7 ≤ bareDegree G v
  change 11 ≤ H.card at hHMin
  change H.card ≤ 14 at hHMax
  have hHigh (v : Fin 67) (hv : v ∈ H) : 6 ≤ bareDegree G v := (mem_filter.mp hv).2
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! hLarge
    exact hv (mem_filter.mpr ⟨mem_univ _, hLarge⟩)
  have hSpokes (v : Fin 67) (hv : v ∈ H) : spokes G H v ≤ 6 :=
    nine_spokes_le_six_of_eleven_to_fourteen_highs hG hNo14 hHMin hHMax hAlpha hLow hv
  have hGrade (v : Fin 67) (hv : v ∈ H) : bareDegree G v ≤ 8 :=
    nine_bare_grade_le_eight_of_at_most_fourteen_highs hG hNo14 hHMax hAlpha hLow hSpokes hv
  refine ⟨?_, ?_⟩
  · intro v hv
    refine ⟨hGrade v hv, hSpokes v hv, fun hv8 => ?_⟩
    by_contra! hLarge
    change 5 < spokes G H v at hLarge
    have hCap := hSpokes v hv
    exact nine_grade_eight_six_spokes_impossible hG hNo14 hAlpha hLow hHMax hGrade
      hv hv8 (by omega)
  · by_contra! hSmall
    exact nine_impossible_of_bare_grade_le_six_of_at_most_fourteen_highs hG hNo14 hHMax hAlpha
      hHigh hLow (fun v hv => by have := hSmall v hv; omega)

#print axioms nine_high_degree_reduction_of_eleven_to_fourteen_highs

end Erdos151.Order67
