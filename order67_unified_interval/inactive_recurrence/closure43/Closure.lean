import Std

namespace Order67.InactiveClosure

/- Numerical interfaces. Graph and finite enumeration hypotheses are external. -/

theorem endpoint (H a r : Nat) (order : 25 ≤ a)
    (partition : H + a + r = 67) :
    H ≤ 42 ∧ (H = 42 → a = 25 ∧ r = 0) := by omega

theorem newPrice (e B Z i E : Nat) (ambient : Z = e + 2*B)
    (induced : e = E + 2*i) (old : Z ≤ 30) (even : 2 ∣ E)
    (price : 607*Z ≤ 17807 + 200*B) :
    E ≤ e ∧ e ≤ 28 ∧ (e = 28 → B = 0) ∧ (Z = 30 → B ≥ 3) := by
  omega

theorem tripleCount (N L : Nat) (basic : N ≥ 15) (Lsub : L ≤ N)
    (summed : 3*(N-L) ≤ 25*(N-15)) :
    (N = 15 ∧ 15 ≤ L) ∨ (N = 16 ∧ 8 ≤ L) ∨
    (N = 17 ∧ 1 ≤ L) ∨ 18 ≤ N := by omega

theorem highLayer (u m n N L : Nat) (basic : N ≥ 15)
    (Lsub : L ≤ N) (summed : 3*(N-L) ≤ 25*(N-15))
    (small : (n = 0 ∧ m = 0) ∨ (n = 1 ∧ (m = 5 ∨ m = 6)))
    (charge : 455*u + 58*N + 12*(N-n) + 215*(L-n) +
      (if m = 5 then 412 else if m = 6 then 597 else 0) ≤ 1565) :
    m = 0 ∧ u = 0 ∧ 17 ≤ N ∧ N ≤ 22 ∧ L ≤ 1 := by
  have h := tripleCount N L basic Lsub summed
  split at charge
  · omega
  · split at charge <;> omega

theorem deficiency (n0 one two three four N L : Nat)
    (heavy : N = three+four) (large : L = four)
    (pop : n0+one+two+three+four = 42)
    (contacts : one+2*two+3*three+4*four = 97)
    (floor : 17 ≤ N) (edge : N = 17 → 1 ≤ L) :
    2*n0+one+13 = N+L ∧ 5 ≤ 2*n0+one := by omega

theorem oneInactive (m ma h c delta : Nat)
    (cross : c + 2*ma = m+h) (budget : h ≤ 7+delta)
    (n5 n6 n7 : Nat) (peeling : 5*n5 + 4*n6 + 3*n7 ≤ c) :
    5*n5 + 4*n6 + 3*n7 + 2*ma ≤ m + 7 + delta := by omega

theorem oldTop (u m n : Nat) (mixed : 3*n ≤ m)
    (size : m = 0 ∨ 5 ≤ m)
    (price : 441*u + 54*m + 48*(m-3*n) ≤ 180) :
    u = 0 ∧ m = 0 ∧ n = 0 := by omega

end Order67.InactiveClosure
