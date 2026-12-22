import Order67ElevenHighNineGradeEight
import Order67ElevenHighNineGradeNine
import Order67ElevenHighNineGradeSeven
import Order67ElevenHighNineGradeSix
import Order67ElevenHighNineInitial

/-! Close the eleven-high order-67 case at ordinary independence nine. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph

open Classical in
theorem Context.nine_impossible {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (c : Context G H) (hAlpha : G.indepNum = 9) : False := by
  have hSpokes (v : Fin 67) (hv : v ∈ H) : spokes G H v ≤ 6 := c.nine_spokes_le_six hAlpha hv
  have hEight (v : Fin 67) (hv : v ∈ H) : bareDegree G v ≤ 8 :=
    c.nine_bare_grade_le_eight hAlpha hSpokes hv
  have hSeven (v : Fin 67) (hv : v ∈ H) : bareDegree G v ≤ 7 :=
    c.nine_bare_grade_le_seven hAlpha hSpokes hEight hv
  exact c.nine_impossible_of_bare_grade_le_six hAlpha
    (fun _ hv => c.nine_bare_grade_le_six_of_bare_grade_le_seven hAlpha hSpokes hSeven hv)

end Erdos151.Order67.ElevenHighThirteen

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
theorem safe_fourteen_of_eleven_highs_of_independence_nine {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hHigh : highCount G = 11) (hAlpha : G.indepNum = 9) :
    ∃ S, 14 ≤ S.card ∧ Safe G S := by
  by_contra hNoSafe
  have hNo14 (S : Finset (Fin 67)) (hSafe : Safe G S) : S.card ≤ 13 := by
    by_contra! hLarge
    exact hNoSafe ⟨S, by omega, hSafe⟩
  let H := univ.filter fun v => 6 ≤ bareDegree G v
  have hLowGrade (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! hLarge
    exact hv (mem_filter.mpr ⟨mem_univ _, hLarge⟩)
  let c : ElevenHighThirteen.Context G H :=
    ⟨hG, hNo14, hHigh, fun _ hv => (mem_filter.mp hv).2, hLowGrade⟩
  exact c.nine_impossible hAlpha

theorem transversal_le_53_of_eleven_highs_of_independence_nine {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hHigh : highCount G = 11) (hAlpha : G.indepNum = 9) :
    G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) hG (by decide)).mp
    (safe_fourteen_of_eleven_highs_of_independence_nine hG hHigh hAlpha)

#print axioms transversal_le_53_of_eleven_highs_of_independence_nine

end Erdos151.Order67
