import Std

/-! Arithmetic consequences of the safe ten-set argument and charged
    deletion bound. The graph inequalities and profile replay are inputs. -/
namespace Erdos151.Order67.Selection.Zero

/-- If A had safe cap nine, the bare matching and contacts at the
    marked nines would satisfy these incompatible inequalities. -/
theorem safeTenArithmetic (a e B : Int)
    (ha : a ≥ 27) (he : e ≥ 16) (even : e % 2 = 0)
    (matching : 2 * B + e ≤ a) (residual : B ≥ a - 23)
    (full : B = a - 23 → 16 * B ≤ 4 * e)
    (relaxed : B = a - 22 → 14 * B ≤ 4 * e)
    (four : a = 27 → B = 4 →
      ∃ j : Int, 64 ≤ 3 * e + j ∧ 4 * j ≤ 3 * (e - j)) : False := by
  have h₁ : B = a - 23 ∨ B = a - 22 := by omega
  rcases h₁ with h | h
  · have h₂ := full h
    obtain ⟨j, hj⟩ := four (by omega) (by omega)
    omega
  · have h₂ := relaxed h
    omega

/-- The active width shortfall left after subtracting internal excess
    is nonnegative, and can be positive only at bare degree at most four. -/
theorem debit (b h q : Int) (degree : b + h ≤ 13)
    (inside : 8 ≤ q) (part : q ≤ h) :
    let d := 18 - (2*b+h) - (q-8)
    d = 2*(13-b-h) + h-q ∧ 0 ≤ d ∧ (d > 0 → b ≤ 4) := by
  dsimp
  omega

/-- The sum of pure-neighbour charges at an active vertex is covered
    by eight times its debit, independent of completion. -/
theorem refund (b h q t : Int) (degree : b + h ≤ 13)
    (inside : 8 ≤ q) (part : q ≤ h) (spokes : t ≤ b) :
    let d := 18 - (2*b+h) - (q-8)
    2*t*d ≤ 8*d := by
  obtain ⟨_, hd, small⟩ := debit b h q degree inside part
  dsimp
  by_cases zero : 18 - (2*b+h) - (q-8) = 0
  · simp [zero]
  · have pos : 0 < 18 - (2*b+h) - (q-8) := by omega
    have bound : 2*t ≤ 8 := by
      have := small pos
      omega
    exact Int.mul_le_mul_of_nonneg_right bound hd

/-- The three one-side minima come from the integer projection. -/
theorem endpoint (X E r : Nat) (support : r ≤ 2)
    (zero : r = 0 → E + 63 ≤ X)
    (one : r = 1 → E + 67 ≤ X)
    (two : r = 2 → E + 72 ≤ X) :
    E + 63 + 4*r ≤ X ∧ 2*E + 124 + 7*r < 2*X := by omega

end Erdos151.Order67.Selection.Zero

#print axioms Erdos151.Order67.Selection.Zero.safeTenArithmetic
#print axioms Erdos151.Order67.Selection.Zero.debit
#print axioms Erdos151.Order67.Selection.Zero.refund
#print axioms Erdos151.Order67.Selection.Zero.endpoint
