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

namespace Order67Rank23

theorem walk_bounds (d q P X w : Nat)
    (lower : 2*q ≤ X) (groups : 3*q ≤ X+P) (upper : X ≤ 2*w)
    (eight : d=8 → 27 ≤ q ∧ (q=27 → P ≤ 25))
    (nine : d=9 → 31 ≤ q ∧ (q=31 → P ≤ 18) ∧ (q=32 → P ≤ 28) ∧
      (q=33 → P ≤ 31))
    (ten : d=10 → 36 ≤ q ∧ (q=36 → P ≤ 31) ∧ (q=37 → P ≤ 32) ∧
      (q=38 → P ≤ 34)) :
    (d=8 → 56 ≤ X ∧ 28 ≤ w) ∧ (d=9 → 68 ≤ X ∧ 34 ≤ w) ∧
    (d=10 → 77 ≤ X ∧ 39 ≤ w) := by omega

theorem eleven_walk (q P j r s w : Nat) (lo : 39 ≤ q)
    (groups : P+3*r ≤ 33) (cycle : q=39 → P ≤ 22)
    (singles : s ≤ 2*j+r) (contacts : 2*(q+j) ≤ w+P+s) :
    47 ≤ w := by omega

theorem twelve_tight (q P j r s w : Nat) (lo : 42 ≤ q)
    (groups : P+2*r ≤ 24) (singles : s ≤ 2*j+r)
    (contacts : 2*(q+j) ≤ w+P+s) (budget : w ≤ 60) :
    q=42 ∧ w=60 ∧ P=24 ∧ r=0 := by omega

theorem excess (a b f E z : Nat)
    (order : a+b+f=23) (cut : E+z=5*a+4*b+3*f)
    (coverage : 56*a+68*b+77*f+8*z ≤ 40*a+36*b+30*f+5*E+352)
    (density : 8 ≤ b+2*f) (parity : (b+2*f)%2=0) :
    21*b+41*f+13*z ≤ 559 ∧ b+2*f ≤ 26 ∧ 77 ≤ E := by omega

#print axioms walk_bounds
#print axioms eleven_walk
#print axioms twelve_tight
#print axioms excess
end Order67Rank23
