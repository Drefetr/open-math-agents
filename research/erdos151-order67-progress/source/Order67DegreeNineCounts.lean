import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases

/-! Finite arithmetic for the isolated-mark and deficient-low arguments. -/

namespace Erdos151.Order67.DegreeNine

/-- In the one-isolate mixed terminal, at least two choices contribute a
second contact into the four discarded lows. -/
theorem one_isolate_mixed_fibers {privateLowGood lowGood extra contacts : ℕ}
    (hPrivate : privateLowGood ≤ 4) (hGood : 6 ≤ lowGood)
    (hExtra : lowGood ≤ privateLowGood + extra)
    (hObserved : 7 + extra ≤ contacts) (hCapacity : contacts ≤ 8) : False := by
  omega

/-- The two-isolate mixed terminal cannot fit its compulsory contacts into
the allowance on the four discards. -/
theorem two_isolate_mixed_fibers {q retained deficit privateHigh lowGood extra contacts : ℕ}
    (hShared : 0 < q)
    (hPrivate : privateHigh + (if q = 1 then 1 else 0) ≤ 4 + retained)
    (hGood : 6 ≤ lowGood + deficit)
    (hExtra : lowGood ≤ privateHigh + extra)
    (hObserved : 6 + q + extra ≤ contacts)
    (hBudget : contacts + retained + deficit ≤ 9) : False := by
  by_cases h : q = 1 <;> simp [h] at hPrivate <;> omega

/-- The conservative lower bounds at orders 48 through 63 in Table 9 of
Goedgebeur and Radziszowski, `e(3, 13, n)`. -/
def ramseyThirteenEdgeFloor (n : ℕ) : ℕ :=
  ([146, 157, 167, 177, 189, 200, 212, 223, 234, 247, 260, 275, 289, 303, 319, 334]
    : List ℕ).getD (n - 48) 0

theorem ramseyThirteen_affine_at_62 {d : ℕ} (hd : d ≤ 13) :
    216 + 6 * d ≤ d * d + ramseyThirteenEdgeFloor (61 - d) := by
  interval_cases d <;> decide

theorem ramseyThirteen_affine_at_63 {d : ℕ} (hd : d ≤ 13) :
    236 + 5 * d ≤ d * d + ramseyThirteenEdgeFloor (62 - d) := by
  interval_cases d <;> decide

theorem ramseyThirteen_affine_at_64 {d : ℕ} (hd : d ≤ 13) :
    230 + 7 * d ≤ d * d + ramseyThirteenEdgeFloor (63 - d) := by
  interval_cases d <;> decide

/-- The bare high cut and the absence of grade-nine seven-spoke choices
force an independent twelve to choose at least seven highs. -/
theorem zero_marks_without_nine_seven_width {highs lowDeficit gradeDeficit : ℕ}
    (hDeficit : lowDeficit ≤ 4) (hGrade : highs ≤ lowDeficit + gradeDeficit)
    (hCut : 24 + gradeDeficit ≤ 4 * highs) :
    7 ≤ highs ∧ (highs = 7 → 3 ≤ lowDeficit ∧ gradeDeficit ≤ 4) := by
  omega

/-- A high other than `(9,7)` and `(9,6)` pays at least two weighted
deficit units. A `(9,6)` high pays one. -/
theorem no_nine_seven_deficit_weight {b c : ℕ} (hb : b ≤ 9) (hc : c ≤ 7)
    (hType : ¬ (b = 9 ∧ c = 7)) :
    2 ≤ (7 - c) + 2 * (9 - b) + (if b = 9 ∧ c = 6 then 1 else 0) := by
  split <;> omega

/-- A width-seven independent twelve without `(9,7)` highs chooses at least
two `(9,6)` highs. -/
theorem zero_marks_width_seven_two_nine_six {ι : Type*} (S : Finset ι) (b c : ι → ℕ)
    (hb : ∀ x ∈ S, b x ≤ 9) (hc : ∀ x ∈ S, c x ≤ 7)
    (hType : ∀ x ∈ S, ¬ (b x = 9 ∧ c x = 7)) (hWidth : S.card = 7)
    (hDeficit : (∑ x ∈ S, (7 - c x)) ≤ 4)
    (hCut : 24 + (∑ x ∈ S, (9 - b x)) ≤ 4 * S.card) :
    2 ≤ (S.filter fun x => b x = 9 ∧ c x = 6).card := by
  have hSum := Finset.sum_le_sum fun x hx =>
    no_nine_seven_deficit_weight (hb x hx) (hc x hx) (hType x hx)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_boole] at hSum
  have hFourteen : (7 : ℕ) • (2 : ℕ) = 14 := by decide
  simp [Finset.sum_const, hWidth, hFourteen] at hSum
  omega

/-- If every grade-nine choice spends at least two low-spoke deficit units,
the raw floor requires at least eight highs. -/
theorem zero_marks_without_nine_six_width {highs gradeNine lowDeficit : ℕ}
    (hRaw : 84 ≤ 60 + 3 * highs + gradeNine)
    (hCosts : 2 * gradeNine ≤ lowDeficit) (hDeficit : lowDeficit ≤ 4) :
    8 ≤ highs := by
  omega

end Erdos151.Order67.DegreeNine
