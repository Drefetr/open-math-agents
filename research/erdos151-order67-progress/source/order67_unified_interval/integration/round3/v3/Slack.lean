import Std

namespace Erdos151.Order67.Integration.Transfer

/-- At e = 22 the first two histogram minima, the two-bare comparison
    at K ≤ 97 and the two prices bound the entire active degree deficit. -/
theorem slack (b u K N : Nat)
    (balance : K + 2*b + u = 103)
    (lo : b ≤ 1 → 102 ≤ K + 2*b)
    (two : b = 2 → K ≤ 97 → 20 ≤ N)
    (eight : b ≤ 3 → 15 ≤ N)
    (first : 607*(22+2*b) + 397*u ≤ 17807+200*b)
    (price : b ≤ 3 → 660*(22+2*b) + 450*u + 78*N ≤ 19770+120*b) :
    b ≤ 4 ∧ u ≤ 2 ∧ (u = 2 → b = 2 ∧ K = 97 ∧ 20 ≤ N ∧ N ≤ 25) := by
  by_cases h : b ≤ 1
  · have := lo h
    omega
  by_cases hh : b = 2
  · have hp := price (by omega)
    by_cases hk : K ≤ 97
    · have := two hh hk
      omega
    · omega
  by_cases hb : b = 3
  · have hp := price (by omega)
    have := eight (by omega)
    omega
  omega

/-- For e=22, b=2, u=2 each additional large contact costs 78,
    and each surplus incidence beyond three costs 72. -/
theorem residual (N J k0 : Nat) (h : 20 ≤ N)
    (hp : 660*26 + 450*2 + 60*k0 + 78*N + 72*J ≤ 19770+120*2) :
    10*k0 + 13*(N-20) + 12*J ≤ 65 := by
  omega

#print axioms slack
#print axioms residual
end Erdos151.Order67.Integration.Transfer

namespace Erdos151.Order67.Integration.Transfer

/-- With the additional reduced-host diameter bounds the same support
    has an internal bare edge and total degree slack at most one. -/
theorem reduced (b u K N : Nat) (balance : K + 2*b + u = 103)
    (h0 : b = 0 → 104 ≤ K) (h1 : b = 1 → 101 ≤ K)
    (h2 : b = 2 → 98 ≤ K)
    (eight : b ≤ 3 → 15 ≤ N)
    (first : 607*(22+2*b) + 397*u ≤ 17807+200*b)
    (price : b ≤ 3 → 660*(22+2*b) + 450*u + 78*N ≤ 19770+120*b) :
    1 ≤ b ∧ b ≤ 4 ∧ u ≤ 1 ∧ (b = 1 → u = 0) := by
  by_cases h : b ≤ 3
  · have := eight h
    have := price h
    omega
  omega

#print axioms reduced
end Erdos151.Order67.Integration.Transfer
