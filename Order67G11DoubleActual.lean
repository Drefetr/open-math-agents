import Order67G11DoubleRaw
import Order67G11DoubleAnchor
import Order67G11DoubleConditions

/-! The clipped and raw inequalities use one and the same set of missed
pairs. The high-degree gain does not spend any additional clipped units. -/
namespace Erdos151.Order67.G11.Double
open Finset SimpleGraph G12 Generalisation12.Luna
open scoped Classical

theorem conditions (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13) (K : Nat) :
    Conditions G X K (missed G) := by
  refine ⟨total_missed G h4 cap, only_pure G, ?_, fun v => (base G h4 cap K v).2⟩
  intro v
  by_cases ten : G.degree v = 10 ∧ bareDegree G v = 10
  · have h := (base G h4 cap K v).1
    rw [show increase (G.degree v) (bareDegree G v) = 0 by simp [increase,ten.1], add_zero]
    exact h.trans (Nat.add_le_add_right (low_price_bound G X v) _)
  simpa only [rates,TwentyFive.Budget.raw,Bool.false_eq_true,if_false,if_neg ten] using
    (increase_le G X h4 cap v).trans (Nat.le_add_right _ (4 * missed G v))

#print axioms conditions
end Erdos151.Order67.G11.Double
