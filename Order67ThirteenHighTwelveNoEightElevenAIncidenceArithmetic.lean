import Order67ThirteenHighTwelveNoEightElevenAActiveProfile

/-! Arithmetic core of the eleven-terminal low-incidence count. -/
namespace Erdos151.Order67
open Finset

open Classical in
theorem eleven_a_low_incidence_arithmetic
    {α : Type*} [DecidableEq α] (L : Finset α) (m w cost : α → ℕ)
    (hCard : L.card = 54) (hMultiplicity : (∑ x ∈ L, m x) = 55)
    (hWeight : ∀ x ∈ L, w x ≤ 2)
    (hCost : ∀ x ∈ L, m x * (m x - 1) + m x * w x ≤ cost x) :
    (∑ x ∈ L, w x) + 2 ≤ ∑ x ∈ L, cost x := by
  have hPoint : ∀ x ∈ L, 2 * m x + w x ≤ cost x + 2 := by
    intro x hx
    have hw := hWeight x hx
    have hc := hCost x hx
    by_cases hm : m x = 0
    . simp [hm] at *; omega
    . have hm1 : 1 ≤ m x := by omega
      have hmSub : m x - 1 + 1 = m x := by omega
      nlinarith
  have hs := sum_le_sum hPoint
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hCard, hMultiplicity] at hs
  omega

#print axioms eleven_a_low_incidence_arithmetic
end Erdos151.Order67
