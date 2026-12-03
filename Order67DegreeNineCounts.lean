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

end Erdos151.Order67.DegreeNine
