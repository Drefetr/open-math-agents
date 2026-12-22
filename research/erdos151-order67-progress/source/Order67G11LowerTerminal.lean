import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Int.Defs

/-!
Arithmetic for the weighted deletion proof in StrongerDeletion.md.
Index j represents j.val + 1 deleted vertices. The table contains the
lower bounds T₁₂ at orders 41 through 65 from Order67LowerOverlap.md.
The comparison theorem takes the resulting summed neighbourhood
inequality as its hypothesis.
-/
namespace Erdos151.Order67.G11.LowerTerminal
open Finset
open scoped Classical

def theta : ℕ → ℤ
  | 10 => 6
  | 11 => 16
  | 12 => 30
  | 13 => 44
  | _ => 0

def order (j : Fin 12) := 66 - j.val

def edgeFloor (n : ℕ) : ℤ :=
  [91,97,104,112,120,128,136,146,157,167,178,190,201,
   213,225,237,250,261,275,289,303,319,334,350,365].getD (n-41) 0

def f (j : Fin 12) (i : Fin 14) : ℤ :=
  2 * ((i.val : ℤ) * i.val + edgeFloor (order j - 1 - i.val)) - (order j : ℤ)*i.val

def target (j : Fin 12) : ℤ :=
  [37224,35665,34164,32665,31135,29692,28130,26706,25371,
   24020,22612,21354].getD j.val 0

private def a (j : Fin 12) : ℤ :=
  [1,158,55,158,55,58,29,58,29,58,29,58].getD j.val 0
private def b (j : Fin 12) : ℤ :=
  [1,153,52,145,49,51,24,51,24,49,26,49].getD j.val 0
private def k (j : Fin 12) : ℤ :=
  [564,83948,27758,75180,24606,24824,11252,23084,10498,
   20648,10498,19024].getD j.val 0

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem increments : ∀ u v : Fin 14, u.val ≤ v.val →
    theta u.val ≤ theta v.val ∧
    theta v.val - theta u.val ≤ 14*((v.val : ℤ) - u.val) := by
  decide +kernel

private theorem prices : ∀ j : Fin 12, 0 ≤ a j ∧ 0 < b j ∧
    b j * (target j - 1) < (order j : ℤ) * k j ∧
    ∀ i : Fin 14, k j ≤ b j * (58 * (i.val : ℤ) - theta i.val) + a j * f j i := by
  decide +kernel

private theorem sum_mono {I : Type} (S : Finset I) {x y : I → ℤ}
    (h : ∀ i ∈ S, x i ≤ y i) : ∑ i ∈ S, x i ≤ ∑ i ∈ S, y i := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact Int.add_le_add (h _ (mem_insert_self _ _))
      (ih fun j hj => h _ (mem_insert_of_mem hj))

private theorem times_sum {I : Type} (S : Finset I) (x : I → ℤ) (z : ℤ) :
    z * (∑ i ∈ S, x i) = ∑ i ∈ S, z * x i := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => rw [sum_insert hi,sum_insert hi,Int.mul_add,ih]

/-- From the exact total degree and neighbour-degree sums, convert the
local closed-neighbourhood edge bounds into the summed comparison row. -/
theorem summed {V : Type} (S : Finset V) (j : Fin 12) (size : S.card = order j)
    (d : V → Fin 14) (D : V → ℤ) (m : ℤ)
    (handshake : (∑ v ∈ S, ((d v).val : ℤ)) = 2*m)
    (twosteps : (∑ v ∈ S, D v) = ∑ v ∈ S, ((d v).val : ℤ)*(d v).val)
    (deletions : ∀ v ∈ S, D v + edgeFloor (order j - 1 - (d v).val) ≤ m) :
    (∑ v ∈ S, f j (d v)) ≤ 0 := by
  have total := sum_mono S deletions
  rw [sum_add_distrib,twosteps,sum_const,Int.nsmul_eq_mul,size] at total
  simp only [f,sum_sub_distrib,← times_sum,sum_add_distrib,handshake]
  rw [Int.mul_left_comm (order j : ℤ) 2]
  omega

/-- The comparison degree dominates the residual bare degree. -/
theorem comparison {V : Type} (S : Finset V) (j : Fin 12) (size : S.card = order j)
    (bare d : V → Fin 14)
    (dom : ∀ v ∈ S, (bare v).val ≤ (d v).val)
    (closed : (∑ v ∈ S, f j (d v)) ≤ 0) :
    target j ≤ 58 * (∑ v ∈ S, ((d v).val : ℤ)) - ∑ v ∈ S, theta (bare v).val := by
  obtain ⟨ha,hb,hk,hp⟩ := prices j
  have point (v : V) (hv : v ∈ S) :
      k j ≤ b j * (58 * ((d v).val : ℤ) - theta (bare v).val) + a j * f j (d v) := by
    have ht := (increments (bare v) (d v) (dom v hv)).1
    exact le_trans (hp (d v)) (Int.add_le_add
      (Int.mul_le_mul_of_nonneg_left (by omega) (by omega)) (le_refl _))
  have total := sum_mono S point
  rw [sum_const,Int.nsmul_eq_mul,size,sum_add_distrib,← times_sum,← times_sum,
    sum_sub_distrib,← times_sum] at total
  have err := Int.mul_le_mul_of_nonneg_left closed ha
  rw [Int.mul_zero] at err
  by_contra bad
  have under : 58 * (∑ v ∈ S, ((d v).val : ℤ)) - (∑ v ∈ S, theta (bare v).val)
      ≤ target j - 1 := by omega
  have := Int.mul_le_mul_of_nonneg_left under (show 0 ≤ b j by omega)
  omega

/-- The two painted comparisons need only satisfy the combined degree bound. -/
theorem terminal {V : Type} (S : Finset V) (j : Fin 12) (size : S.card = order j)
    (bare d₁ d₂ : V → Fin 14) (P : ℤ)
    (dom₁ : ∀ v ∈ S, (bare v).val ≤ (d₁ v).val)
    (dom₂ : ∀ v ∈ S, (bare v).val ≤ (d₂ v).val)
    (closed₁ : (∑ v ∈ S, f j (d₁ v)) ≤ 0)
    (closed₂ : (∑ v ∈ S, f j (d₂ v)) ≤ 0)
    (combined : (∑ v ∈ S, ((d₁ v).val : ℤ)) + (∑ v ∈ S, ((d₂ v).val : ℤ)) ≤ P) :
    target j ≤ 29 * P - ∑ v ∈ S, theta (bare v).val := by
  have p := comparison S j size bare d₁ dom₁ closed₁
  have q := comparison S j size bare d₂ dom₂ closed₂
  omega

/-- The weighted cost used at one step of the recursion. -/
theorem payment {P P' Ψ Ψ' q y : ℤ}
    (price : P' + 36 - 4*y + 2*q ≤ P)
    (lost : Ψ - Ψ' ≤ 14 * (5-y)) :
    29*P' - Ψ' + 974 - 102*y + 58*q ≤ 29*P - Ψ := by omega

/-- A vertex common to all critical supports permits immediate termination.
The nonnegative sum D−e of the live differences dominates y−q. -/
theorem single {P P' Ψ Ψ' q y D e : ℤ}
    (price : P' + 36 - 4*y + 2*q ≤ P)
    (lost : Ψ - Ψ' ≤ 14 * (5-y))
    (nonneg : 0 ≤ q) (small : y ≤ 5) (debt : y-q ≤ D-e)
    (endprice : target 0 ≤ 29*P' - Ψ') :
    29*1336 ≤ 29*P - Ψ + (766 + 58 * min 5 (D-e)) := by
  have h := payment price lost
  have ht : target 0 = 37224 := by decide
  omega

#print axioms increments
#print axioms summed
#print axioms comparison
#print axioms terminal
#print axioms payment
#print axioms single
end Erdos151.Order67.G11.LowerTerminal
