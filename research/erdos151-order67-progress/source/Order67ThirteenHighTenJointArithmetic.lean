import Mathlib

/-!
Numerical consequences of the graph-level joint bounds.
Use natural-number costs D = sum (13 - d + p), C = sum (15 - ell + p).
These are the negatives of the D and L contributions in JointBound.md.
The input inequalities must be supplied by double counting on actual sets.
-/

namespace Erdos151.Order67.JointArithmetic

/-- Charge the retained root contacts only above what E already paid.
T = max 2 t. The high-side excess E includes the surcharge T - 2. -/
theorem raw_charge {N A f E excess T r : ℕ}
    (hFloor : 5*N + f + excess ≤ 5*N + A)
    (hHigh : E ≤ excess) (hRoot : E + r ≤ excess + T) :
    f + E + (r - T) ≤ A := by omega

/-- Total ordinary deficit after charging the retained root. -/
theorem ordinary_charge {N D E O T r : ℕ}
    (hCost : 134 + D + O ≤ 17*N)
    (hHigh : E ≤ O) (hRoot : E + r ≤ O + T) :
    134 + D + E + (r - T) ≤ 17*N := by omega

/-- Here ord already subtracts the pure-anchor correction. The graph proof
splits the high-anchor contribution into the low and high destinations.
Use adjustedLow = sum (ell + 1 - p), shifting each term by one so that
even a pure high with no ordinary low neighbour contributes a natural. -/
theorem low_charge {N m s C O q ord hh adjustedLow : ℕ}
    (hOrd : 134 + O ≤ 4*N + ord)
    (hSplit : ord + 14*s ≤ 13*N + adjustedLow + hh)
    (hHH : hh + 2*s + q ≤ 2*m + O)
    (hC : adjustedLow + C = 16*s) :
    134 + C + q ≤ 17*N + 2*m := by omega

/-- Seven or more starting neighbours preclude local orders at most eight. -/
theorem local_order {N j r O : ℕ}
    (h7 : 7 ≤ j) (hKeep : 2*j ≤ N+r)
    (hExcess : r ≤ O+2) (hCost : 134+O ≤ 17*N) : 9 ≤ N := by omega

/-- Counting the old and added high neighbours. w is an upper bound on
the number of admissible selected extras. u counts enlargement steps. -/
theorem mixed_bounds {j s t k w u oldHigh oldLow added : ℕ}
    (hKeep : j ≤ oldHigh+oldLow+u)
    (hOld : oldHigh ≤ t + min w k)
    (hNew : s ≤ oldHigh+added) (hSteps : added ≤ 2*u) :
    s ≤ t+2*u+min w k ∧ j ≤ oldLow+u+t+min w k := by omega

/-- All three old high anchors have grade nine and are pure.
Each unit of low-fibre gain requires three eligible high holders. -/
theorem pure_three_impossible {priv gains eligible : ℕ}
    (hLo : 2*58+7 ≤ 6*13+3*9+priv)
    (hHi : priv ≤ 3+12+gains)
    (hCost : 3*gains ≤ eligible) (hExterior : eligible ≤ 8) : False := by omega

/-- With two pure nines and an eight, no gain is possible. -/
theorem pure_two_needs_eleven {priv d : ℕ}
    (hLo : 2*58+7 ≤ 6*13+2*9+d+priv)
    (hHi : priv ≤ 1+1+2+12) : 11 ≤ d := by omega

#print axioms raw_charge
#print axioms ordinary_charge
#print axioms low_charge
#print axioms local_order
#print axioms mixed_bounds
#print axioms pure_three_impossible
#print axioms pure_two_needs_eleven

end Erdos151.Order67.JointArithmetic
