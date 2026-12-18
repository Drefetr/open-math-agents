import Std

/-! Local and aggregate implications of the omission comparison.
    Graph colouring, choice of omitted edges and integer prices are external. -/
namespace Erdos151.Order67.Integration.Omission

/-- Omit at most one edge and never the minority edge. Each colour
    still meets the triangle. The first three bits are the colours,
    the last three indicate omissions. -/
theorem keep_both : ∀ a b c x y z : Bool,
    (a ≠ b ∨ b ≠ c) →
    (x = true → b ≠ c ∧ y = false ∧ z = false) →
    (y = true → a ≠ c ∧ z = false) →
    (z = true → a ≠ b) →
    ∀ col : Bool, (a = col ∧ x = false) ∨ (b = col ∧ y = false) ∨
                  (c = col ∧ z = false) := by
  intro a b c x y z h hx hy hz col
  cases a <;> cases b <;> cases c <;> cases col <;> simp_all <;> grind

/-- Delete the independent active neighbours. J and T count incident
    marked edges and triangles lost, respectively. -/
theorem surplus (M triangles J T M' T' δ bad r : Nat)
    (edges : M' + J = M) (tris : T' + T = triangles)
    (delta : triangles = M + δ)
    (slack : 312*δ + 318*bad ≤ 1592)
    (links : J + 2*r ≤ T + bad) :
    T' + 2*r ≤ M' + 5 := by omega

/-- If no inactive low can be promoted then the reduced endpoint
    exclusion also rules out this original support size. -/
theorem promote (a H : Nat) (low : a+H ≤ 67)
    (monotone : 33 ≤ H) (excluded : H ≠ 33) :
    34 ≤ H ∧ a ≤ 33 := by omega

end Erdos151.Order67.Integration.Omission

#print axioms Erdos151.Order67.Integration.Omission.keep_both
#print axioms Erdos151.Order67.Integration.Omission.surplus
#print axioms Erdos151.Order67.Integration.Omission.promote
