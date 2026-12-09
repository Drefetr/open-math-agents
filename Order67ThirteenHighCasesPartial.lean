import Order67NormalForm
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
Using `Order67NormalForm`, the remaining obligations may assume the
bare-maximal, triangle-minimal normal form (`DiameterTwo G`, purity at
`9 <= bareDegree G u`, and absence of an admissible partial edge coloring).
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

open Classical in
/-- Normal-form version of the thirteen-high boundary reduction: because
`highCount G ≤ 12` and `highCount G = 13, G.indepNum = 9` are unconditionally
closed, the remaining `h ≥ 14`, `10 ≤ α ≤ 12`, and `α = 13` branches receive
`DiameterTwo G`, purity at bare degree at least nine, and the partial-coloring
obstruction. -/
theorem transversal_le_53_of_normal_form_many_middle_top_cases
    (many : ∀ G : SimpleGraph (Fin 67), G.CliqueFree 4 →
      (¬ ∃ S, 14 ≤ S.card ∧ Safe G S) → 14 ≤ highCount G →
      (∀ v, G.degree v ≤ 13) → DiameterTwo G →
      (∀ u, 9 ≤ bareDegree G u → PureAt G u) →
      (∀ sign : Fin 67 → Fin 67 → Option Bool, (∀ a b, sign a b = sign b a) →
        (∀ a b, Bare G a b → sign a b ≠ some false) →
        (∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c →
          (triangleHasColor sign false a b c ↔ triangleHasColor sign true a b c)) →
        ¬ ∃ a b c, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧ sign a b = some false) →
      ∃ S, 14 ≤ S.card ∧ Safe G S)
    (middleIndep : ∀ G : SimpleGraph (Fin 67), G.CliqueFree 4 →
      (¬ ∃ S, 14 ≤ S.card ∧ Safe G S) → highCount G = 13 →
      (∀ v, G.degree v ≤ 13) → DiameterTwo G →
      (∀ u, 9 ≤ bareDegree G u → PureAt G u) →
      (∀ sign : Fin 67 → Fin 67 → Option Bool, (∀ a b, sign a b = sign b a) →
        (∀ a b, Bare G a b → sign a b ≠ some false) →
        (∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c →
          (triangleHasColor sign false a b c ↔ triangleHasColor sign true a b c)) →
        ¬ ∃ a b c, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧ sign a b = some false) →
      10 ≤ G.indepNum → G.indepNum ≤ 12 →
      ∃ S, 14 ≤ S.card ∧ Safe G S)
    (topIndep : ∀ G : SimpleGraph (Fin 67), G.CliqueFree 4 →
      (¬ ∃ S, 14 ≤ S.card ∧ Safe G S) → highCount G = 13 →
      (∀ v, G.degree v ≤ 13) → DiameterTwo G →
      (∀ u, 9 ≤ bareDegree G u → PureAt G u) →
      (∀ sign : Fin 67 → Fin 67 → Option Bool, (∀ a b, sign a b = sign b a) →
        (∀ a b, Bare G a b → sign a b ≠ some false) →
        (∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c →
          (triangleHasColor sign false a b c ↔ triangleHasColor sign true a b c)) →
        ¬ ∃ a b c, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧ sign a b = some false) →
      G.indepNum = 13 →
      ∃ S, 14 ≤ S.card ∧ Safe G S)
    (G : SimpleGraph (Fin 67)) (hG : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ 53 := by
  refine transversal_le_53_of_normal_form_at_most_twelve
    (fun F hF hHigh => safe_fourteen_of_at_most_twelve_highs (G := F) hF hHigh)
    ?_ G hG
  intro F hF hNoSafe hHigh hDegree hDiam hPure hNoColor
  by_cases hMany : 14 ≤ highCount F
  · exact many F hF hNoSafe hMany hDegree hDiam hPure hNoColor
  have hExact : highCount F = 13 := by omega
  have hNo14 (S : Finset (Fin 67)) (hS : Safe F S) : S.card ≤ 13 := by
    by_contra! hLarge
    exact hNoSafe ⟨S, by omega, hS⟩
  have hNine : 9 ≤ F.indepNum := indepNum_ge_nine_of_no_safe_fourteen hF hNo14
  have hUpper : F.indepNum ≤ 13 := indepNum_le_thirteen_of_no_safe_fourteen hNoSafe
  by_cases hSmall : F.indepNum = 9
  · exact safe_fourteen_of_thirteen_highs_of_independence_nine (G := F) hF hExact hSmall
  by_cases hTop : F.indepNum = 13
  · exact topIndep F hF hNoSafe hExact hDegree hDiam hPure hNoColor hTop
  exact middleIndep F hF hNoSafe hExact hDegree hDiam hPure hNoColor (by omega) (by omega)

#print axioms transversal_le_53_of_normal_form_many_middle_top_cases

end Erdos151.Order67
