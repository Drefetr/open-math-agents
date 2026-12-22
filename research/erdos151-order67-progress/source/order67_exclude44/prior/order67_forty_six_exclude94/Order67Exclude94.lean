import Std

/- Arithmetic interface for the joint private-group proof.
   C is five times corrected coverage. Graph and catalogue inputs are
   identified in Order67Exclude94.md. -/
namespace Order67Exclude94

theorem rootBound (w c s j q P : Nat)
    (singles : 2*c ≤ P+w+s) (marked : 2*s ≤ 5*j)
    (pool : c = q+j) (walks : c ≤ w) :
    15*q ≤ 5*w + (5*c-s) + 5*P ∧ 10*q ≤ 5*w + (5*c-s) := by
  omega

theorem rootCost (d w c s j q P : Nat)
    (singles : 2*c ≤ P+w+s) (marked : 2*s ≤ 5*j)
    (pool : c = q+j) (walks : c ≤ w)
    (eight : d = 8 → 29 ≤ q ∧ (q = 29 → P ≤ 25) ∧ (q = 30 → P ≤ 28))
    (nine : d = 9 → 33 ≤ q ∧ (q = 33 → P ≤ 18) ∧
      (q = 34 → P ≤ 29) ∧ (q = 35 → P ≤ 31))
    (ten : d = 10 → 38 ≤ q ∧ (q = 38 → P ≤ 31) ∧ (q = 39 → P ≤ 32))
    (eleven : d = 11 → 41 ≤ q ∧ P ≤ 33) :
    (d = 8 → 310 ≤ 5*w + (5*c-s)) ∧
    (d = 9 → 360 ≤ 5*w + (5*c-s)) ∧
    (d = 10 → 400 ≤ 5*w + (5*c-s)) ∧
    (d = 11 → 450 ≤ 5*w + (5*c-s)) := by
  obtain ⟨_,_⟩ := rootBound w c s j q P singles marked pool walks
  omega

theorem highCost (k c s t : Nat) (cap : c ≤ 21)
    (zero : k = 0 → c = 0)
    (one : k = 1 → c ≤ 10+t)
    (pair : k = 2 → c ≤ 17 ∨ 2*c ≤ s+22) :
    5*c-s ≤ 35*k+15+5*t := by omega

theorem internalBound (m E z a b f g W C : Nat)
    (counts : a+b+f+g = 21)
    (degrees : 8*a+9*b+10*f+11*g = 2*m)
    (cut : E+2*m+z = 273)
    (walks : W+8*z ≤ 40*a+36*b+30*f+22*g)
    (roots : 310*a+360*b+400*f+450*g ≤ 5*W+C)
    (highs : C ≤ 35*E+690+10*g) :
    42*m+15*z+2*g ≤ 3939 ∧ m ≤ 93 ∧ (m = 93 → 85 ≤ E) := by
  omega

#print axioms internalBound
#print axioms rootCost
#print axioms highCost
end Order67Exclude94
