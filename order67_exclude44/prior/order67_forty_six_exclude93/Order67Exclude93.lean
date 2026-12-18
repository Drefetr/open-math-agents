import Std

namespace Order67Exclude93

-- X and C are scaled by five. q = c - j.
theorem localCost (d q w X P : Nat)
    (walk : X ≤ 10*w) (pool : 10*q ≤ X) (priv : 15*q ≤ X+5*P)
    (eight : d = 8 → 29 ≤ q ∧ (q = 29 → P ≤ 25) ∧ (q = 30 → P ≤ 28))
    (nine : d = 9 → 33 ≤ q ∧ (q = 33 → P ≤ 18) ∧
      (q = 34 → P ≤ 28) ∧ (q = 35 → P ≤ 31) ∧ (q = 36 → P ≤ 34))
    (ten : d = 10 → 38 ≤ q ∧ (q = 38 → P ≤ 31 ∧ 45 ≤ w) ∧
      (q = 39 → P ≤ 32) ∧ (q = 40 → P ≤ 34) ∧ (q = 41 → P ≤ 39))
    (eleven : d = 11 → 41 ≤ q ∧ P ≤ 33 ∧ (q = 41 → P ≤ 22)) :
    (d = 8 → 310 ≤ X ∧ 1085 ≤ 3*X+5*w) ∧
    (d = 9 → 370 ≤ X ∧ 1295 ≤ 3*X+5*w) ∧
    (d = 10 → 415 ≤ X ∧ 1470 ≤ 3*X+5*w) ∧
    (d = 11 → 465 ≤ X ∧ 1630 ≤ 3*X+5*w) := by
  omega

theorem highWalk (w c s j P r : Nat)
    (single : 2*c ≤ w+P+s) (pool : c=38+j)
    (five : s ≤ 2*j+r) (groups : P+3*r ≤ 31) :
    45 ≤ w := by omega

theorem incompatible (a b f g z W C : Nat)
    (bdeg : b+2*a = 24+g) (fdeg : f+3+2*g = a)
    (walks : W+2*a+2*g+8*z ≤ 774) (highs : C+35*z ≤ 3735+10*g)
    (roots : 310*a+370*b+415*f+465*g ≤ 5*W+C)
    (weighted : 1085*a+1295*b+1470*f+1630*g ≤ 20*W+3*C) : False := by
  have lower : 6+g+15*z ≤ a := by omega
  have upper : a+53*z ≤ 3+g := by omega
  omega

theorem bound (m E z a b f g W C : Nat)
    (counts : a+b+f+g = 21)
    (degrees : 8*a+9*b+10*f+11*g = 2*m)
    (cut : E+2*m+z = 273)
    (walks : W+8*z ≤ 40*a+36*b+30*f+22*g)
    (highs : C ≤ 35*E+690+10*g)
    (roots : 310*a+370*b+415*f+465*g ≤ 5*W+C)
    (weighted : 1085*a+1295*b+1470*f+1630*g ≤ 20*W+3*C) :
    m ≤ 92 ∧ (m = 92 → 87 ≤ E) := by
  omega
#print axioms localCost
#print axioms highWalk
#print axioms bound
end Order67Exclude93
