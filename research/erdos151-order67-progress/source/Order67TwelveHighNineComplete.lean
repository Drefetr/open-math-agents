import Order67ElevenHighNineInitial
import Order67ManyHighNineGradeNine
import Order67TwelveHighNineGradeEight
import Order67TwelveHighNineGradeSeven

/-! The order-67 case with twelve highs and ordinary independence nine. -/
namespace Erdos151.Order67

open Finset SimpleGraph ElevenHighThirteen

open Classical in
theorem safe_fourteen_of_twelve_highs_of_independence_nine {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hHigh : highCount G = 12) (hAlpha : G.indepNum = 9) :
    ∃ S, 14 ≤ S.card ∧ Safe G S := by
  by_contra hNoSafe
  have hNo14 (S : Finset (Fin 67)) (hSafe : Safe G S) : S.card ≤ 13 := by
    by_contra! hLarge
    exact hNoSafe ⟨S, by omega, hSafe⟩
  let H := (univ : Finset (Fin 67)).filter fun v => 6 ≤ bareDegree G v
  have hH12 : H.card = 12 := hHigh
  have hHMin : 11 ≤ H.card := by omega
  have hHMax : H.card ≤ 14 := by omega
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! hLarge
    exact hv (mem_filter.mpr ⟨mem_univ _, hLarge⟩)
  have hHighGrade (v : Fin 67) (hv : v ∈ H) : 6 ≤ bareDegree G v := (mem_filter.mp hv).2
  have hSpokes (v : Fin 67) (hv : v ∈ H) : spokes G H v ≤ 6 :=
    nine_spokes_le_six_of_eleven_to_fourteen_highs hG hNo14 hHMin hHMax hAlpha hLow hv
  have hGradeEight (v : Fin 67) (hv : v ∈ H) : bareDegree G v ≤ 8 :=
    nine_bare_grade_le_eight_of_at_most_fourteen_highs hG hNo14 hHMax hAlpha hLow hSpokes hv
  have hGradeSeven (v : Fin 67) (hv : v ∈ H) : bareDegree G v ≤ 7 :=
    nine_bare_grade_le_seven_of_twelve_highs hG hNo14 hH12 hAlpha hHighGrade hLow
      hSpokes hGradeEight hv
  exact nine_impossible_of_twelve_highs_of_bare_grade_le_seven hG hNo14 hH12 hAlpha
    hHighGrade hLow hSpokes hGradeSeven

theorem transversal_le_53_of_twelve_highs_of_independence_nine {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hHigh : highCount G = 12) (hAlpha : G.indepNum = 9) :
    G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) hG (by decide)).mp
    (safe_fourteen_of_twelve_highs_of_independence_nine hG hHigh hAlpha)

#print axioms transversal_le_53_of_twelve_highs_of_independence_nine

end Erdos151.Order67
