import Mathlib

/-!
Numerical component only. Each row comes from an actual local endpoint.
s = high width, m = all marks, k = selected marks, δ = spoke deficit,
η = total grade slack including low deficits, λ = excess at omitted lows,
W = raw grade sum, f = the effective floor. On nonmarks the grade bound
is b ≤ 10 + (7-c)₊, and on marks it is b ≤ 9. The grade-twelve bound
c ≤ 4 means that equality at positive deficit requires (11,6).
-/
namespace Erdos151.Order67.SevenSpokes

theorem eleven_six_shape {n s W f k m δ η lam : ℕ}
    (hn : (n = 11 ∧ f = 74) ∨ (n = 12 ∧ f = 84))
    (hs : s+17 ≤ 2*n) (hk : k ≤ m)
    (hRaw : f+20 ≤ W+n)
    (hCap : W+k+η = 5*n+5*s+δ)
    (hBudget : f+m+17+δ+lam ≤ 6*n+26+2*k) :
    n = 12 ∧ s = 7 ∧ m = k ∧ 3+δ = m ∧ η = 0 ∧ lam = 0 := by
  rcases hn with h | h <;> omega

/-- When all marks are picked, any unmarked selected vertex is inactive.
Thus a selected (11,6) vertex would give a second endpoint with five old
unmarked neighbours retained and at least three marks, impossible.
This eliminates positive deficit in every equality endpoint at (11,6).
The same argument handles an equality endpoint at (10,7) of order 11. -/
theorem no_inactive_eleven_six {s k m δ : ℕ}
    (hs : s = 7) (hk : m = k) (hδ : 3+δ = m)
    (hInactive : 5+k ≤ s) : False := by omega

theorem ten_seven_shape {n s W f k m δ η lam : ℕ}
    (hn : (n = 10 ∧ f = 63) ∨ (n = 11 ∧ f = 74) ∨ (n = 12 ∧ f = 84))
    (hs : s+17 ≤ 2*n) (hk : k ≤ m)
    (hRaw : f+18 ≤ W+n)
    (hCap : W+k+η = 5*n+5*s+δ)
    (hBudget : f+m+17+δ+lam ≤ 6*n+26+2*k)
    (hEq : k = m → η = 0 → δ = 0) :
    n = 12 ∧ s = 7 ∧ 90 ≤ W ∧ m+3+δ+lam ≤ 2*k := by
  rcases hn with h | h | h <;> omega

/-- t counts the selected (10,7) vertices. The bound hT follows from
b ≤ 9+(7-c)₊ off this type once selected (11,6)'s have been excluded.
In the k < m case below δ = 0 directly by the budget. -/
theorem ten_seven_supply {m k δ lam t W : ℕ}
    (hm : m ≤ 5) (hk : k ≤ m) (hk4 : k ≤ 4)
    (hl : 90 ≤ W) (hB : m+3+δ+lam ≤ 2*k)
    (hT : W ≤ 88+δ+t) :
    m-k < t ∧ (k = 3 → m = 3 ∧ 2 ≤ t) ∧ (k = 3 ∨ k = 4) := by
  omega

/-- A selected active (10,7) is charged to a distinct omitted mark.
If a root is inactive, at most four selected highs lie outside its
three high neighbours. For k=4 the unmarked selections are all old.
For k=3 there is just one new unmarked selection. -/
theorem inactive_has_inactive_neighbour {m k t a b : ℕ}
    (ht : m-k < t) (h3 : k = 3 → m = 3 ∧ 2 ≤ t)
    (h34 : k = 3 ∨ k = 4) (ha : a+k ≤ m)
    (hb : b+k ≤ 4) : a+b < t := by omega

theorem inactive_pair_impossible {m k j δ ε lam : ℕ}
    (hk : k ≤ m) (hj : j ≤ m) (hk4 : k ≤ 4) (hj4 : j ≤ 4)
    (hB : m+3+δ ≤ 2*k) (hC : m+3+ε+lam ≤ 2*j)
    (hCross : k+j ≤ m+2+lam) : False := by omega

/-- In a mixed probe at m=5, λ is the omitted-low excess. The second
grade bound uses b≤12 on every unmarked high and b≤9 on a mark. -/
theorem mixed_five {n s W f k δ η lam : ℕ}
    (hn : (n = 9 ∧ f = 52) ∨ (n = 10 ∧ f = 63) ∨
      (n = 11 ∧ f = 74) ∨ (n = 12 ∧ f = 84))
    (hs : s+17 ≤ 2*n) (hk : k ≤ 4)
    (hRaw : f+16 ≤ W+n)
    (hCap : W+k+η = 5*n+5*s+δ)
    (hMax : W+3*k ≤ 5*n+7*s)
    (hBudget : f+5+17+δ+lam ≤ 6*n+27+2*k)
    (hEq : η = 0 → δ = 0) :
    s+17 = 2*n ∧ 2+lam < k := by
  rcases hn with h | h | h | h <;> omega

#print axioms eleven_six_shape
#print axioms ten_seven_shape
#print axioms ten_seven_supply
#print axioms inactive_pair_impossible
#print axioms mixed_five
end Erdos151.Order67.SevenSpokes
