import Std

namespace Order67Rank23

theorem rank_sum (a b m c t8 t9 e : Nat)
    (n : a + b = 23) (deg : 8*a+9*b=2*m)
    (rank : 3*m ≤ t8+t9) (links : t8 ≤ 8*a+c)
    (residual : 2*e+18*b=40*b+b*b+2*t9+2*c) :
    41*b+b*b+184 ≤ 2*e := by omega

theorem max_residual (b e M : Nat) (hi : b ≤ 23)
    (total : 41*b+b*b+184 ≤ 2*e) (cap : e ≤ b*M) : 35 ≤ M := by
  apply Classical.byContradiction
  intro h
  have small := Nat.mul_le_mul_left b (show M ≤ 34 by omega)
  have cases : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨
    b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 ∨ b = 11 ∨ b = 12 ∨ b = 13 ∨
    b = 14 ∨ b = 15 ∨ b = 16 ∨ b = 17 ∨ b = 18 ∨ b = 19 ∨ b = 20 ∨
    b = 21 ∨ b = 22 ∨ b = 23 := by omega
  rcases cases with h0|h0|h0|h0|h0|h0|h0|h0|h0|h0|h0|h0|h0|h0|h0|h0|h0|h0|h0|h0|h0|h0|h0|h0 <;> subst b <;> omega

#print axioms rank_sum
#print axioms max_residual
end Order67Rank23
