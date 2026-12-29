import Std

/-!
Arithmetic in Four.md. The graph arguments giving the incidence bounds
and the finite enumeration of seven rows are separate.
-/

namespace Erdos151.Redirect91.Four

/-- If every outside row misses some residual top, using at most two
    rows on each side per top leaves at most three repeated memberships. -/
theorem repeat_budget (p h m u l d w q : Int)
    (size : h = p - 3) (order : 4 * p + 5 ≤ m)
    (parts : m = 4 + u + l + d + w) (overlap : q = 4 * h - u)
    (left : l + w ≤ 8) (right : d + w ≤ 8) :
    q + w ≤ 3 := by omega

/-- A disjoint residual top forces maximal repeat count and no slack.
    In this equality the paper argument gives even repeat count. -/
theorem disjoint_equality (h q weight : Int) (pos : 1 ≤ h)
    (budget : q ≤ 3) (lower : h * (h + 2) ≤ weight)
    (upper : weight ≤ h * (h - 1) + q * h) :
    q = 3 ∧ weight = h * (h - 1) + q * h := by
  have e : h * (h + 2) = h * (h - 1) + 3 * h := by grind
  have eq : q = 3 := by
    apply Classical.byContradiction
    intro bad
    have lt := Int.mul_lt_mul_of_pos_right (show q < 3 by omega) (show 0 < h by omega)
    omega
  subst q
  omega

/-- If the chosen top has one shared point, t is the number of other
    tops containing that point. Drop the 3-t genuine matched neighbours. -/
theorem single_shared_impossible (h q t weight : Int)
    (size : 7 ≤ h) (budget : q ≤ 3) (other : t = 1 ∨ t = 2)
    (lower : (h - 1) * (h + 2) ≤ weight)
    (upper : weight ≤ h * (h - 1) + 1 + (q - t) * h - 2 * (3 - t)) :
    False := by
  have hq := Int.mul_le_mul_of_nonneg_right budget (show 0 ≤ h by omega)
  have e : (h - 1) * (h + 2) = h * (h - 1) + 2 * h - 2 := by grind
  rcases other with rfl | rfl
  · have : (q - 1) * h = q * h - h := by grind
    omega
  · have : (q - 2) * h = q * h - 2 * h := by grind
    omega

/-- Exchange one occurrence of a point of count three for a point
    of count zero or one. Here the contribution is twice the pair count. -/
theorem exchange (r : Nat) (small : r ≤ 1) :
    2 * 1 + (r + 1) * r < 3 * 2 + r * (r - 1) := by
  have : r = 0 ∨ r = 1 := by omega
  rcases this with rfl | rfl <;> decide

#print axioms repeat_budget
#print axioms disjoint_equality
#print axioms single_shared_impossible
#print axioms exchange

end Erdos151.Redirect91.Four
