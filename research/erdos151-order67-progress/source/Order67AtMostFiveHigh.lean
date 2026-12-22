import Order67AtMostFiveHighVerifiedFloors
import Order67IndependenceNine

/-! Close the order-67 safe-set bound with at most five high vertices. -/

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
theorem safe_fourteen_of_at_most_five_highs {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hHigh : highCount G ≤ 5) :
    ∃ S, 14 ≤ S.card ∧ Safe G S := by
  by_contra hNoSafe
  have hNo14 (S : Finset (Fin 67)) (hSafe : Safe G S) : S.card ≤ 13 := by
    by_contra! hLarge
    exact hNoSafe ⟨S, by omega, hSafe⟩
  exact hNoSafe (safe_fourteen_of_at_most_five_highs_of_independence_nine
    hG (indepNum_ge_nine_of_no_safe_fourteen hG hNo14) hHigh)

theorem transversal_le_53_of_at_most_five_highs {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hHigh : highCount G ≤ 5) : G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) hG (by decide)).mp
    (safe_fourteen_of_at_most_five_highs hG hHigh)

#print axioms transversal_le_53_of_at_most_five_highs

end Erdos151.Order67
