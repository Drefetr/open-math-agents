import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Int.Defs

/-!
The integral dual test used by Order67Lower.py. A positive defect is
allowed in an individual column. Its cost is bounded by the maximum
defect in that family times the family's total multiplicity bound.
-/
namespace Erdos151.Order67.G11.LowerDual
open Finset
open scoped Classical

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

variable {Row Col Family : Type} [Fintype Row] [Fintype Col] [Fintype Family]
    [DecidableEq Family]

/-- All prices and scores may have either sign. Equality rows have
unrestricted prices, and greater-than-or-equal rows have nonnegative
prices. The family bound is on the sum of multiplicities. -/
theorem certificate (eqRow : Row → Prop) (family : Col → Family)
    (a : Row → Col → ℤ) (rhs price : Row → ℤ) (score mult : Col → ℤ)
    (limit defect : Family → ℤ) (scale target : ℤ)
    (scale_pos : 0 < scale)
    (feasible : ∀ r, if eqRow r then (∑ i, mult i * a r i) = rhs r
        else rhs r ≤ ∑ i, mult i * a r i)
    (sign : ∀ r, ¬eqRow r → 0 ≤ price r)
    (nonneg : ∀ i, 0 ≤ mult i)
    (bounds : ∀ k, (∑ i ∈ univ.filter (fun j => family j = k), mult i) ≤ limit k)
    (positive : ∀ k, 0 ≤ defect k)
    (columns : ∀ i, scale * score i + (∑ r, price r * a r i) ≤ defect (family i))
    (check : -(target * scale) - (∑ r, price r * rhs r) +
        (∑ k, limit k * defect k) < 0) :
    (∑ i, mult i * score i) < target := by
  have row (r : Row) : price r * rhs r ≤ price r * (∑ i, mult i * a r i) := by
    have u := feasible r
    split at u
    · rw [u]
    exact Int.mul_le_mul_of_nonneg_left u (sign _ (by assumption))
  have rsum : (∑ r, price r * rhs r) ≤ ∑ i, mult i * ∑ r, price r * a r i := by
    refine (sum_mono univ fun r _ => row r).trans ?_
    simp only [times_sum]
    rw [sum_comm]
    apply le_of_eq
    exact sum_congr rfl fun i _ => sum_congr rfl fun r _ => Int.mul_left_comm _ _ _
  have pay : (∑ i, mult i * defect (family i)) ≤ ∑ k, limit k * defect k := by
    rw [← sum_fiberwise univ family]
    apply sum_mono
    intro k _
    apply le_trans _ (Int.mul_le_mul_of_nonneg_right (bounds k) (positive k))
    rw [Int.mul_comm _ (defect k),times_sum]
    apply le_of_eq
    exact sum_congr rfl fun i h => by rw [(mem_filter.mp h).2,Int.mul_comm]
  have weighted := sum_mono univ fun i _ =>
    Int.mul_le_mul_of_nonneg_left (columns i) (nonneg i)
  have total : scale * (∑ i, mult i * score i) +
      (∑ i, mult i * ∑ r, price r * a r i) ≤ ∑ i, mult i * defect (family i) := by
    rw [times_sum,← sum_add_distrib]
    refine le_trans ?_ weighted
    apply le_of_eq
    exact sum_congr rfl fun i _ => by rw [Int.mul_add, Int.mul_left_comm scale]
  rw [Int.mul_comm target scale] at check
  exact Int.lt_of_mul_lt_mul_left (by omega : scale * (∑ i, mult i * score i) < scale * target)
    (by omega)

#print axioms certificate
end Erdos151.Order67.G11.LowerDual
