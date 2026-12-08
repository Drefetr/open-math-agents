import Order67Reduction
import Order67AtMostTwelveHigh
import Order67ThirteenHighNineUnconditional

/-!
# Partial assembly at the thirteen-high boundary

The `highCount <= 12` obligation is discharged by
`safe_fourteen_of_at_most_twelve_highs`, and the `highCount = 13`,
`indepNum <= 9` obligation is discharged by
`safe_fourteen_of_thirteen_highs_of_independence_nine`.

Thus the order-67 clique-transversal bound follows from the three remaining
obligations: at least fourteen highs, the middle independence range
`10 <= alpha <= 12` at thirteen highs, and the top case `alpha = 13`.
-/

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
theorem transversal_le_53_of_many_middle_top_cases
    (many : ∀ G : SimpleGraph (Fin 67), G.CliqueFree 4 → 14 ≤ highCount G →
      (∀ v, G.degree v ≤ 13) → ∃ S, 14 ≤ S.card ∧ Safe G S)
    (middleIndep : ∀ G : SimpleGraph (Fin 67), G.CliqueFree 4 → highCount G = 13 →
      (∀ v, G.degree v ≤ 13) → 10 ≤ G.indepNum → G.indepNum ≤ 12 →
      ∃ S, 14 ≤ S.card ∧ Safe G S)
    (topIndep : ∀ G : SimpleGraph (Fin 67), G.CliqueFree 4 → highCount G = 13 →
      (∀ v, G.degree v ≤ 13) → G.indepNum = 13 →
      ∃ S, 14 ≤ S.card ∧ Safe G S)
    (G : SimpleGraph (Fin 67)) (hG : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ 53 := by
  refine transversal_le_53_of_thirteen_high_cases
    (fun F hF hHigh => safe_fourteen_of_at_most_twelve_highs (G := F) hF hHigh)
    many ?_ middleIndep topIndep G hG
  intro F hF hHigh _hDegree hSmall
  by_contra hNoSafe
  have hNo14 (S : Finset (Fin 67)) (hS : Safe F S) : S.card ≤ 13 := by
    by_contra! hLarge
    exact hNoSafe ⟨S, by omega, hS⟩
  have hNine : 9 ≤ F.indepNum := indepNum_ge_nine_of_no_safe_fourteen hF hNo14
  exact hNoSafe (safe_fourteen_of_thirteen_highs_of_independence_nine (G := F) hF hHigh (by omega))

#print axioms transversal_le_53_of_many_middle_top_cases

end Erdos151.Order67
