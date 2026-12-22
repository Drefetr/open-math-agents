import Std

/-! Scaled partner deficits and the two simultaneous price branches. -/
namespace Erdos151.Order67.Integration.Terminal

/-- Each entry records the cost of a terminal partner and its integer
    coefficient after clearing the denominators. -/
structure Entry where
  cost : Nat
  weight : Nat

def payment (w : Nat) (p : Entry) := p.weight * (w - p.cost)

private theorem list_lower (w F scale count : Nat) (items : List Entry)
    (cost : ∀ p ∈ items, p.cost ≤ F)
    (price : ∀ p ∈ items, scale ≤ count * p.weight) :
    items.length * (scale * (w - F)) ≤ count * (items.map (payment w)).sum := by
  induction items with
  | nil => simp
  | cons p ps ih =>
    have r := ih (fun q h => cost q (by simp [h])) (fun q h => price q (by simp [h]))
    have t : scale * (w - F) ≤ count * payment w p := by
      unfold payment
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul (price p (by simp)) (Nat.sub_le_sub_left (cost p (by simp)) w)
    simp only [List.length_cons, Nat.succ_mul, List.map_cons, List.sum_cons, Nat.mul_add]
    omega

/-- The lower ledger receives contributions from all eligible partners
    of this same first deletion. Other nonnegative entries may be added. -/
theorem weighted (w F scale : Nat) (items : List Entry)
    (nonempty : 0 < items.length)
    (cost : ∀ p ∈ items, p.cost ≤ F)
    (price : ∀ p ∈ items, scale ≤ items.length * p.weight) :
    scale * w ≤ scale * F + (items.map (payment w)).sum := by
  have h := list_lower w F scale items.length items cost price
  have le := Nat.le_of_mul_le_mul_left h nonempty
  rw [Nat.mul_sub] at le
  omega

/-- Each branch has its own simultaneous collection of lower bounds. -/
theorem alternatives (P : Prop) (X c d : Nat)
    (common : P → c ≤ X) (other : ¬ P → d ≤ X) :
    min c d ≤ X := by
  by_cases h : P
  · exact Nat.le_trans (Nat.min_le_left c d) (common h)
  · exact Nat.le_trans (Nat.min_le_right c d) (other h)

/-- At even X, zero cut and full active degree, exterior shortfall
    below nine must be positive. The sum identity assumes pure exterior. -/
theorem even_target (a H X u shortfall edges : Nat) (size : a+H=67)
    (balance : 2*edges + u + shortfall = 13*a + 9*H + X)
    (even : X%2=0) : 0 < u ∨ 0 < shortfall := by omega

end Erdos151.Order67.Integration.Terminal

#print axioms Erdos151.Order67.Integration.Terminal.weighted
#print axioms Erdos151.Order67.Integration.Terminal.alternatives
#print axioms Erdos151.Order67.Integration.Terminal.even_target
