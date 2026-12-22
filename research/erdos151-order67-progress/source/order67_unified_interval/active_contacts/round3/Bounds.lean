import Std

/-! Arithmetic only. The graph arguments and the finite verification of
the price and contact hypotheses are external to this file. -/
namespace Erdos151.Order67.ActiveContacts.Round3

theorem support25 (e B u K : Nat) (parity : 2 ∣ e)
    (price : 607 * (e + 2 * B) + 397 * u ≤ 17807 + 200 * B)
    (three : B = 3 → 665 * (e + 2 * B) + 455 * u + 58 * 15 ≤
      25 * 715 + 42 * 55 + 200 * B)
    (cut : K + e + 2 * B + u = 125)
    (zero : B = 0 → 104 ≤ K) (one : B = 1 → 102 ≤ K)
    (two : B = 2 → 98 ≤ K) :
    e ≤ 22 ∧ (B ≤ 1 → e ≤ 20) ∧
    (e = 22 → 2 ≤ B ∧ B ≤ 4) := by
  omega

theorem mixed (n c L R : Nat) (peel : 0 < n → 3*n + 2 ≤ c)
    (clip : c ≤ 3*n + L + R) (small : L + R ≤ 1) : n = 0 := by
  omega

theorem critical (E i e : Nat) (induced : e = E + 2*i)
    (bound : e ≤ 22) : E ≤ 22 ∧ (E = 22 → i = 0) := by
  omega

theorem surplus (X E s : Nat) (lb : E + 63 + s ≤ X)
    (upper : 2 * X ≤ 2 * E + 123) : False := by
  omega

end Erdos151.Order67.ActiveContacts.Round3
