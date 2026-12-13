import Order67ThirteenHighTenGrade23Scalar

/-! Weighted inequalities for private low fibres at six- and seven-contact centres. -/
namespace Erdos151.Order67.TenSlack
open Finset
open scoped Classical

def privateFlag (B g p : Nat) : Nat := if p=2 ∧ B<9+2*g then 1 else 0

def privateRow (B g d u p : Nat) : Prop :=
  6≤g ∧ g≤10 ∧ 1≤d ∧ 2*g+u≤24 ∧ (g=6 → u≤11) ∧ (g=6 → d=1 → u≤10) ∧
  (g≤8 → 2*g+u=24 → 2≤d) ∧ (g=9 → 3≤d) ∧ (g=10 → 6≤d) ∧
  p≤2 ∧ (0<p → 15+g≤B) ∧ (p=2 → g+2≤u+d)

set_option maxHeartbeats 1600000 in
theorem private_scalar {V : Type} (P : Finset V) (g d u p : V → Nat) (B : Nat)
    (cases : P.card=6 ∨ P.card=7) (lb : 21≤B)
    (score : (∑ v∈P,g v)=5*P.card+B)
    (cap : (∑ v∈P,d v)+P.card≤B+3) (top : (∑ v∈P,d v)≤21)
    (seven : P.card=7 → (∑ v∈P,d v)≤20)
    (many : 16*P.card≤52+∑ v∈P,(u v+p v))
    (single : (∑ v∈P,privateFlag B (g v) (p v))≤1)
    (rows : ∀ v∈P,privateRow B (g v) (d v) (u v) (p v)) : False := by
  have dot (a b e F : Nat)
      (pt : ∀ g d u p, privateRow B g d u p →
        a*(u+p)+b*g≤F+d+e*privateFlag B g p)
      (bad : P.card*F+(∑ v∈P,d v)+e<a*(∑ v∈P,(u v+p v))+b*(∑ v∈P,g v)) : False := by
    have h := sum_le_sum (s:=P) fun v hv => pt _ _ _ _ (rows v hv)
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,←mul_sum,←mul_sum,←mul_sum] at h
    have small := Nat.mul_le_mul_left e single
    rw [mul_one] at small
    omega
  by_cases big : 25≤B ∨ (P.card=6 ∧ 24≤B)
  · refine dot 2 7 0 74 ?_ (by omega)
    intro g d u p h
    unfold privateRow at h
    omega
  rcases cases with six|sev
  · have : B≤23 := by omega
    interval_cases B
    · refine dot 2 5 0 54 ?_ (by omega)
      intro g d u p h
      unfold privateRow at h
      unfold privateFlag
      split <;> omega
    · refine dot 2 7 0 72 ?_ (by omega)
      intro g d u p h
      unfold privateRow at h
      unfold privateFlag
      split <;> omega
    · refine dot 1 5 0 48 ?_ (by omega)
      intro g d u p h
      unfold privateRow at h
      unfold privateFlag
      split <;> omega
  · have : B≤24 := by omega
    interval_cases B
    · refine dot 1 3 0 30 ?_ (by omega)
      intro g d u p h
      unfold privateRow at h
      unfold privateFlag
      split <;> omega
    · refine dot 1 3 1 30 ?_ (by omega)
      intro g d u p h
      unfold privateRow at h
      unfold privateFlag
      split <;> omega
    · refine dot 2 7 2 72 ?_ (by omega)
      intro g d u p h
      unfold privateRow at h
      unfold privateFlag
      split <;> omega
    · refine dot 5 13 3 149 ?_ (by omega)
      intro g d u p h
      unfold privateRow at h
      unfold privateFlag
      split <;> omega

#print axioms private_scalar
end Erdos151.Order67.TenSlack
