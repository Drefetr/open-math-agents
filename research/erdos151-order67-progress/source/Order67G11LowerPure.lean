import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Int.Defs

/-!
At internal excess at most fourteen, deletion of any live vertex leaves
a colourable marked graph. These lemmas convert the two comparison
inequalities at a pure root into the sum row of Order67Small29.py.
-/
namespace Erdos151.Order67.G11.LowerPure
open Finset
open scoped Classical

/-- The drop in T₁₂ on deleting one more vertex is at most twelve
for the four degrees in the pure-root row. -/
def localFloor (i : ℕ) : ℤ :=
  match i with
  | 52 => 190
  | 53 => 201
  | 54 => 213
  | 55 => 225
  | 56 => 237
  | _ => 0

theorem step {b : ℕ} (lo : 10 ≤ b) (hi : b ≤ 13) :
    localFloor (66-b) ≤ localFloor (65-b) + 12 := by
  have : b = 10 ∨ b = 11 ∨ b = 12 ∨ b = 13 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> decide

/-- Delete a live neighbour of the pure root. No other neighbour is
adjacent to that vertex, as every edge at the root is bare. -/
theorem adjacent {W cost neighbourSum floor : ℤ}
    (comparison : 2*(neighbourSum-cost) + 4*floor ≤ W-2*cost) :
    2*neighbourSum ≤ W-4*floor := by omega

/-- With no live neighbour at this root, the eight live marked
incidences of the deleted vertex cannot decrease the neighbour sum. -/
theorem nonadjacent {b : ℕ} (lo : 10 ≤ b) (hi : b ≤ 13)
    {W cost neighbourSum loss : ℤ} (lost : loss + 8 ≤ cost)
    (comparison : 2*(neighbourSum-loss) + 4*localFloor (65-b) ≤ W-2*cost) :
    2*neighbourSum ≤ W-4*localFloor (66-b)+32 := by
  have := step lo hi
  omega

private theorem sum_mono {I : Type} (S : Finset I) {a b : I → ℤ}
    (h : ∀ i ∈ S, a i ≤ b i) : ∑ i ∈ S, a i ≤ ∑ i ∈ S, b i := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact Int.add_le_add (h _ (mem_insert_self _ _))
      (ih fun j hj => h _ (mem_insert_of_mem hj))

private theorem times_sum {I : Type} (S : Finset I) (a : I → ℤ) (z : ℤ) :
    z * (∑ i ∈ S, a i) = ∑ i ∈ S, z * a i := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => rw [sum_insert hi,sum_insert hi,Int.mul_add,ih]

/-- Use an upper bound on total width and a lower bound on the number
of pure roots to remove the product of the two actual counts. -/
theorem product_bound {W upper m count : ℤ} (hw : W ≤ upper) (hm : m ≤ count) :
    W*count + m*upper ≤ upper*count + m*W := by
  have h := Int.mul_le_mul_of_nonneg_left hm (show 0 ≤ upper-W by omega)
  rw [Int.sub_mul,Int.sub_mul, Int.mul_comm _ m, Int.mul_comm W m] at h
  omega

/-- The row is summed over original vertices. H is the high set,
P its subset of pure roots, and A v x records a bare incidence.
The penalty at a pure x is 4T₁₂(66-bₓ)−32[no live neighbour].
An upper bound on the width at v is used for the correction on H∖P. -/
theorem sum_row {V : Type} [Fintype V]
    (A : V → V → Prop) [DecidableRel A]
    (H P : Finset V) (sub : P ⊆ H)
    (w u penalty : V → ℤ) (upper m : ℤ)
    (bound : ∀ v, w v ≤ u v)
    (hw : (∑ v, w v) ≤ upper) (hm : m ≤ (P.card : ℤ))
    (root : ∀ x ∈ P, 2 * (∑ v ∈ univ.filter (fun v => A v x), w v)
      ≤ (∑ v, w v) - penalty x) :
    m*upper ≤ (∑ v, (m-2*((H.filter (A v)).card : ℤ))*w v) +
      (∑ x ∈ P, (upper - penalty x)) +
      (∑ x ∈ H \ P, ∑ v ∈ univ.filter (fun v => A v x), 2*u v) := by
  let W := ∑ v, w v
  let q (x) := ∑ v ∈ univ.filter (fun v => A v x), 2*w v
  have pure : (∑ x ∈ P, q x) ≤ ∑ x ∈ P, (W - penalty x) := by
    apply sum_mono
    intro x hx
    unfold q
    rw [← times_sum]
    exact root x hx
  have extra : (∑ x ∈ H \ P, q x) ≤
      ∑ x ∈ H \ P, ∑ v ∈ univ.filter (fun v => A v x), 2*u v := by
    exact sum_mono _ fun x _ => sum_mono _ fun v _ =>
      Int.mul_le_mul_of_nonneg_left (bound v) (by decide)
  have flip : (∑ x ∈ H, q x) = ∑ v, 2*((H.filter (A v)).card : ℤ)*w v := by
    simp only [q,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro v _
    rw [← sum_filter,sum_const,Int.nsmul_eq_mul,← Int.mul_assoc,Int.mul_comm _ 2]
  have forward : (∑ v, (m-2*((H.filter (A v)).card : ℤ))*w v) =
      m*W - ∑ x ∈ H, q x := by
    simp only [W,flip,Int.sub_mul,sum_sub_distrib,times_sum]
  have split := sum_sdiff (f:=q) sub
  have prod := product_bound hw hm
  rw [forward]
  rw [sum_sub_distrib,sum_const,Int.nsmul_eq_mul,Int.mul_comm _ W] at pure
  rw [sum_sub_distrib,sum_const,Int.nsmul_eq_mul,Int.mul_comm (P.card : ℤ) upper]
  change W * _ + _ ≤ _ + m * W at prod
  omega

#print axioms nonadjacent
#print axioms sum_row
end Erdos151.Order67.G11.LowerPure
