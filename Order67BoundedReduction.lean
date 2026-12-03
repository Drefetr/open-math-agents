import Order67Reduction

/-!
# Conditional reduction for at most thirteen high vertices

This module separates the bounded milestone from the unrestricted order-67 problem.
The proofs for at most twelve highs and for exactly thirteen highs are explicit theorem
parameters. No case with fourteen or more highs is assumed or proved here.

In particular, this module does not certify the manuscript's case analyses. It supplies the
correct bounded assembly once those analyses have been proved with their own dependencies.
-/

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
/-- Assemble the exactly-thirteen-high case from its independence ranges.
The small range includes independence below nine, so the wrapper does not silently assume
the predecessor's independence lower bound. All three case proofs remain parameters. -/
theorem safe_fourteen_of_exact_thirteen_independence_cases
    (smallIndep : ∀ G : SimpleGraph (Fin 67), G.CliqueFree 4 → highCount G = 13 →
      (∀ v, G.degree v ≤ 13) → G.indepNum ≤ 9 → ∃ S, 14 ≤ S.card ∧ Safe G S)
    (middleIndep : ∀ G : SimpleGraph (Fin 67), G.CliqueFree 4 → highCount G = 13 →
      (∀ v, G.degree v ≤ 13) → 10 ≤ G.indepNum → G.indepNum ≤ 12 →
      ∃ S, 14 ≤ S.card ∧ Safe G S)
    (topIndep : ∀ G : SimpleGraph (Fin 67), G.CliqueFree 4 → highCount G = 13 →
      (∀ v, G.degree v ≤ 13) → G.indepNum = 13 → ∃ S, 14 ≤ S.card ∧ Safe G S)
    (G : SimpleGraph (Fin 67)) (hK4 : G.CliqueFree 4) (hCount : highCount G = 13)
    (hDegree : ∀ v, G.degree v ≤ 13) :
    ∃ S, 14 ≤ S.card ∧ Safe G S := by
  classical
  by_contra hNoSafe
  have hUpper := indepNum_le_thirteen_of_no_safe_fourteen hNoSafe
  apply hNoSafe
  by_cases hSmall : G.indepNum ≤ 9
  · exact smallIndep G hK4 hCount hDegree hSmall
  by_cases hTop : G.indepNum = 13
  · exact topIndep G hK4 hCount hDegree hTop
  exact middleIndep G hK4 hCount hDegree (by omega) (by omega)

open Classical in
/-- Conditional bounded assembly. The only case hypotheses cover at most twelve highs and
exactly thirteen highs. A vertex of ambient degree at least fourteen is handled directly by
its safe open neighborhood, so the exactly-thirteen-high input needs only the degree cap. -/
theorem safe_fourteen_of_highCount_le_thirteen_of_cases
    (low : ∀ G : SimpleGraph (Fin 67), G.CliqueFree 4 → highCount G ≤ 12 →
      ∃ S, 14 ≤ S.card ∧ Safe G S)
    (thirteen : ∀ G : SimpleGraph (Fin 67), G.CliqueFree 4 → highCount G = 13 →
      (∀ v, G.degree v ≤ 13) → ∃ S, 14 ≤ S.card ∧ Safe G S)
    (G : SimpleGraph (Fin 67)) (hK4 : G.CliqueFree 4) (hCount : highCount G ≤ 13) :
    ∃ S, 14 ≤ S.card ∧ Safe G S := by
  classical
  by_cases hLow : highCount G ≤ 12
  · exact low G hK4 hLow
  have hExact : highCount G = 13 := by omega
  by_cases hDegree : ∀ v, G.degree v ≤ 13
  · exact thirteen G hK4 hExact hDegree
  push Not at hDegree
  obtain ⟨v, hv⟩ := hDegree
  refine ⟨G.neighborFinset v, ?_,
    Erdos151.Pack_Clique151Pivot_good_neighborhood G hK4 v⟩
  simpa using Nat.succ_le_of_lt hv

open Classical in
/-- The clique-transversal consequence of the explicit bounded case hypotheses. -/
theorem transversal_le_53_of_highCount_le_thirteen_of_cases
    (low : ∀ G : SimpleGraph (Fin 67), G.CliqueFree 4 → highCount G ≤ 12 →
      ∃ S, 14 ≤ S.card ∧ Safe G S)
    (thirteen : ∀ G : SimpleGraph (Fin 67), G.CliqueFree 4 → highCount G = 13 →
      (∀ v, G.degree v ≤ 13) → ∃ S, 14 ≤ S.card ∧ Safe G S)
    (G : SimpleGraph (Fin 67)) (hK4 : G.CliqueFree 4) (hCount : highCount G ≤ 13) :
    G.cliqueTransversalNumber ≤ 53 := by
  apply (exists_safe_iff_transversal_le (k := 14) hK4 (by decide)).mp
  exact safe_fourteen_of_highCount_le_thirteen_of_cases low thirteen G hK4 hCount

open Classical in
/-- The same conditional milestone as a restriction on counterexamples. -/
theorem highCount_ge_fourteen_of_no_safe_fourteen_of_cases
    (low : ∀ G : SimpleGraph (Fin 67), G.CliqueFree 4 → highCount G ≤ 12 →
      ∃ S, 14 ≤ S.card ∧ Safe G S)
    (thirteen : ∀ G : SimpleGraph (Fin 67), G.CliqueFree 4 → highCount G = 13 →
      (∀ v, G.degree v ≤ 13) → ∃ S, 14 ≤ S.card ∧ Safe G S)
    (G : SimpleGraph (Fin 67)) (hK4 : G.CliqueFree 4)
    (hNoSafe : ¬ ∃ S, 14 ≤ S.card ∧ Safe G S) : 14 ≤ highCount G := by
  by_contra hSmall
  apply hNoSafe
  exact safe_fourteen_of_highCount_le_thirteen_of_cases low thirteen G hK4 (by omega)

end Erdos151.Order67
