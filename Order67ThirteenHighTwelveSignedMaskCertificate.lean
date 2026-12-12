import Mathlib

/-! Signed aggregation over shared physical low vertices and exact natural-subtraction identities. -/
namespace Erdos151.Order67.RankTwelveMask
open Finset

/-- A signed inequality for each index, aggregated over physical low vertices.
The maximum over masks must apply to the entire weighted score of a low. -/
theorem reject {L R M : Type*} (lows : Finset L) (rows : Finset R)
    (mask : L → M) (score : R → M → ℤ) (rhs weight : R → ℤ) (K : ℤ)
    (hw : ∀ i ∈ rows, 0 ≤ weight i)
    (hrow : ∀ i ∈ rows, rhs i ≤ ∑ v ∈ lows, score i (mask v))
    (hcap : ∀ v ∈ lows, (∑ i ∈ rows, weight i * score i (mask v)) ≤ K)
    (hstrict : (lows.card : ℤ) * K < ∑ i ∈ rows, weight i * rhs i) : False := by
  have hpoint (i : R) (hi : i ∈ rows) :
      weight i * rhs i ≤ ∑ v ∈ lows, weight i * score i (mask v) := by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hrow i hi) (hw i hi)
  have lower := sum_le_sum hpoint
  rw [sum_comm] at lower
  have upper := sum_le_sum hcap
  rw [sum_const, nsmul_eq_mul] at upper
  exact (not_lt_of_ge (lower.trans upper)) hstrict

/-- Excess charged above two after d selected-high contacts. -/
theorem additional_excess (d x : ℕ) :
    d + x - 2 = (d - 2) + (x - (2 - d)) := by omega

/-- Arithmetic for a tight dropped row. Assign the available selected
contacts among h discarded low neighbours. There is no room for a
discarded low to receive fewer than two if the required count reaches 2*h. -/
theorem dropped_pair {h other this : ℕ}
    (hh : 0 < h) (hfull : 2*h ≤ other + this)
    (hother : other ≤ 2*(h-1)) (hthis : this ≤ 2) :
    this = 2 := by omega

/-- Numerical loss identity used for the zero-mark maximum support. -/
theorem two_units {A E loss : ℕ}
    (hfloor : 24 + E ≤ A) (hid : A + loss = 26 + E) :
    loss ≤ 2 := by omega

#print axioms reject
#print axioms additional_excess
#print axioms dropped_pair
#print axioms two_units
end Erdos151.Order67.RankTwelveMask
