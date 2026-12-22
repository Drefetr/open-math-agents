import Mathlib.Tactic

/-! Arithmetic crossing bounds for seven non-hub highs. -/

namespace Erdos151.Order67.ThirteenHighThirteen

theorem six_isolated_crossing_gain_bound {s δ C : ℕ}
    (hs : s ≤ 7) (hOmitted : C ≤ (7 - s) * min 2 s) (hSelected : C ≤ s + 2 * δ) :
    C ≤ s + δ + 4 := by
  interval_cases s <;> norm_num at * <;> omega

theorem six_isolated_crossing_gain_bound_of_three {s δ C : ℕ}
    (hs : s ≤ 7) (h3 : 3 ≤ s)
    (hOmitted : C ≤ (7 - s) * min 2 s) (hSelected : C ≤ s + 2 * δ) :
    C ≤ s + δ + 2 := by
  interval_cases s <;> norm_num at * <;> omega

theorem six_isolated_crossing_gain_bound_of_four {s δ C : ℕ}
    (hs : s ≤ 7) (h4 : 4 ≤ s)
    (hOmitted : C ≤ (7 - s) * min 2 s) (hSelected : C ≤ s + 2 * δ) :
    C ≤ s + δ + 1 := by
  interval_cases s <;> norm_num at * <;> omega

#print axioms six_isolated_crossing_gain_bound
#print axioms six_isolated_crossing_gain_bound_of_three
#print axioms six_isolated_crossing_gain_bound_of_four
end Erdos151.Order67.ThirteenHighThirteen
