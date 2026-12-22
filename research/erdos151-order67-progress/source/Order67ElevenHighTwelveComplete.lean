import Order67ElevenHighTwelveLargeEightExit
import Order67ElevenHighTwelveSmallEightComplete

/-! Assemble the eleven-high case at ordinary independence twelve. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem Context.twelve_impossible (c : Context G H) (hAlpha : G.indepNum = 12) : False := by
  classical
  by_cases hFew : (H.filter fun v => spokes G H v = 8).card ≤ 6
  · exact c.twelve_impossible_of_at_most_six_eight_spoke_highs hAlpha hFew
  · exact c.twelve_impossible_of_at_least_seven_eight_spoke_highs hAlpha (by omega)

#print axioms Context.twelve_impossible

end Erdos151.Order67.ElevenHighThirteen

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
theorem safe_fourteen_of_eleven_highs_of_independence_twelve {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hHigh : highCount G = 11) (hAlpha : G.indepNum = 12) :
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
  exact c.twelve_impossible hAlpha

theorem transversal_le_53_of_eleven_highs_of_independence_twelve {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hHigh : highCount G = 11) (hAlpha : G.indepNum = 12) :
    G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) hG (by decide)).mp
    (safe_fourteen_of_eleven_highs_of_independence_twelve hG hHigh hAlpha)

#print axioms transversal_le_53_of_eleven_highs_of_independence_twelve

end Erdos151.Order67
