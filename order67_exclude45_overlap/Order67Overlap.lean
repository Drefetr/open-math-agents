import Std

namespace Order67Overlap

/-- If the two peers have small residual degree, the overlap test applies.
Here c counts common neighbours already inside the first residual and
i,j count the additional common neighbours in the pivot link. -/
theorem pair_bound {b c i j a : Nat} (hb : b ≤ 10) (ha : a ≤ 10) (hc : c ≥ 6)
    (blocked : 4 < b - c - i ∨ 4 < a - c - j) : False := by
  omega

/-- A degree-ten twin in J forces the other twin and endpoint to have
degree ten and to have no external neighbours in common with it. -/
theorem twin {b e i j : Nat} (hb : b ≤ 10) (he : e ≤ 10)
    (blocked : 4 < b - 6 - i ∨ 4 < e - 5 - j)
    (isolated : 3 < b - 6 - i ∨ 5 < e - 5 - j) :
    b = 10 ∧ i = 0 ∧ e = 10 ∧ j = 0 := by
  omega

/-- Inclusion-exclusion for three sets of size four in eleven positions.
The three pairwise intersections have been proved empty. -/
theorem packing {a b c : Nat} (ha : a = 4) (hb : b = 4) (hc : c = 4)
    (fits : a+b+c ≤ 11) : False := by
  omega

/-- The endpoint cannot have degree ten once both twins have degree at most nine. -/
theorem endpoint {b c i j : Nat} (hb : b ≤ 9) (hc : c ≤ 9)
    (blocked : 4 < b - 5 - i ∨ 4 < c - 5 - j) : False := by
  omega
end Order67Overlap
