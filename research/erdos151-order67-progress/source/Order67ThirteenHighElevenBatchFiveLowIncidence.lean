import Mathlib

/-!
Conditional arithmetic draft for Generalisation 05. The graph proof still has
to supply the budgets and incidence functions. All products and sums are in
the integers so that a possibly negative lower bound is permissible.
-/

namespace Erdos151.Order67.RankElevenLowIncidence
open Finset

variable {V W : Type*}

/-- For a previously paid high-side excess, additional contacts consume
the remaining free slots before spending any further units of excess. -/
theorem remaining_slots (t x : ℕ) :
    t + x - 2 = (t - 2) + (x - (2 - t)) := by omega

/-- The score guaranteed by one actual terminal. Use this with the costs
for its actual support. The minimum over admissible rows is bounded by
the left hand side. On retained lows, the maximum over admissible rows
is represented by pay. The variable free is max (2 - t) 0, and extra
is the positive excess of the retained contacts beyond free. -/
theorem retained_score {R L : Finset W} {U : Finset V}
    {inc : V → W → ℤ} {cost free extra : V → ℤ} {pay : W → ℤ}
    {β r K e : ℤ} (hSub : R ⊆ L) (hR : r ≤ (R.card : ℤ))
    (hβ : 0 ≤ β) (hK : 0 ≤ K)
    (hCost : ∀ j ∈ U, 0 ≤ cost j ∧ cost j ≤ K)
    (hPay : ∀ l ∈ L, 0 ≤ pay l)
    (hRet : ∀ l ∈ R, β ≤ pay l + ∑ j ∈ U, cost j * inc j l)
    (hFree : ∀ j ∈ U, (∑ l ∈ R, inc j l) ≤ free j + extra j)
    (hExtra : ∀ j ∈ U, 0 ≤ extra j) (hSum : (∑ j ∈ U, extra j) ≤ e) :
    β * r - (∑ j ∈ U, cost j * free j) - K * e ≤ ∑ l ∈ L, pay l := by
  have hPoint (j : V) (hj : j ∈ U) :
      (∑ l ∈ R, cost j * inc j l) ≤ cost j * free j + K * extra j := by
    rw [← mul_sum]
    have h := mul_le_mul_of_nonneg_left (hFree j hj) (hCost j hj).1
    rw [mul_add] at h
    exact h.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (hCost j hj).2 (hExtra j hj)))
  have hRows := sum_le_sum hPoint
  rw [sum_add_distrib, ← mul_sum] at hRows
  have hPool := sum_le_sum hRet
  rw [sum_const, nsmul_eq_mul, mul_comm (R.card : ℤ) β, sum_add_distrib] at hPool
  have hSwap :
      (∑ l ∈ R, ∑ j ∈ U, cost j * inc j l) =
      ∑ j ∈ U, ∑ l ∈ R, cost j * inc j l := sum_comm
  rw [hSwap] at hPool
  have hKeep := mul_le_mul_of_nonneg_left hR hβ
  have hOver := mul_le_mul_of_nonneg_left hSum hK
  have hPos : (∑ l ∈ R, pay l) ≤ ∑ l ∈ L, pay l :=
    sum_le_sum_of_subset_of_nonneg hSub (fun l hl _ => hPay l hl)
  linarith only [hKeep, hOver, hPool, hRows, hPos]

/-- Apply one row at every root. The selected support may differ at each
root. The cap is an upper bound on one low's entire contribution. -/
theorem incidence_budget {L : Finset W} {H Y : Finset V}
    {inc pay : V → W → ℤ} {α c B : V → ℤ} {K : ℤ}
    (hWeight : ∀ j ∈ H, 0 ≤ α j)
    (hDeg : ∀ j ∈ H, c j ≤ ∑ l ∈ L, inc j l)
    (hRows : ∀ i ∈ Y, B i ≤ ∑ l ∈ L, pay i l)
    (hCap : ∀ l ∈ L, (∑ j ∈ H, α j * inc j l) + (∑ i ∈ Y, pay i l) ≤ K) :
    (∑ j ∈ H, α j * c j) + (∑ i ∈ Y, B i) ≤ (L.card : ℤ) * K := by
  have hPoint (j : V) (hj : j ∈ H) :
      α j * c j ≤ ∑ l ∈ L, α j * inc j l := by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hDeg j hj) (hWeight j hj)
  have h1 := sum_le_sum hPoint
  have h2 := sum_le_sum hRows
  rw [sum_comm] at h1 h2
  have h3 := sum_le_sum hCap
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at h3
  exact (add_le_add h1 h2).trans h3

#print axioms remaining_slots
#print axioms retained_score
#print axioms incidence_budget

end Erdos151.Order67.RankElevenLowIncidence
