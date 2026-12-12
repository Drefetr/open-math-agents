import Mathlib

/-!
Conditional arithmetic only for GradeTenLastShape.md.
These are proposed lemmas. The independent-set choices, exact edge
counts, grade propagation and purity must be supplied by graph proofs.
-/

namespace Erdos151.Order67.RankElevenLastShape

/-- For n=9,10,11 the local floor is 11*n-47. Starting from
a bare ten retaining at least 20-n original contacts charges 18-n. -/
theorem grade_ten_needs_four_highs {n t B : ℕ}
    (hn : 10 ≤ n) (hmax : n ≤ 11)
    (hwidth : t + 20 ≤ 3 + 2*n)
    (hraw : B ≤ 5*n + 5*t)
    (hfloor : 11*n+18 ≤ B+47+n) : False := by omega

theorem centre_no_eleven {t B : ℕ}
    (ht : t ≤ 6) (hraw : B ≤ 55 + 4*t)
    (hfloor : 74+7 ≤ B) : False := by omega

theorem centre_spokes {B total nines : ℕ}
    (hraw : B ≤ 20+total) (hfloor : 63+8 ≤ B)
    (hcap : total ≤ 6*8+nines) :
    51 ≤ total ∧ 3 ≤ nines := by omega

/-- A nine-row rooted at a spoke retains at least 18-n bare contacts.
If the centre is present, all other highs come from X. -/
theorem spoke_without_nine_x_centre_present {n t B : ℕ}
    (hn : 9 ≤ n) (hmax : n ≤ 11)
    (hwidth : t + 18 ≤ 3 + 2*n)
    (hraw : B ≤ 5*n + 2 + 3*t)
    (hfloor : 11*n+16 ≤ B+47+n) : False := by omega

/-- If the centre is absent, losing it costs a unit of high width.
At least one original X remains and has grade at most eight. -/
theorem spoke_without_nine_x_centre_absent {n t B : ℕ}
    (hn : 10 ≤ n) (hmax : n ≤ 11)
    (hwidth : t + 18 ≤ 2 + 2*n)
    (hraw : B + 1 ≤ 5*n + 4*t)
    (hfloor : 11*n+16 ≤ B+47+n) : False := by omega

theorem nine_x_needs_width_six {n t B : ℕ}
    (hn : 9 ≤ n) (hmax : n ≤ 11)
    (hwidth : t + 18 ≤ 2 + 2*n)
    (hraw : B ≤ 5*n + 4*t + 1)
    (hfloor : 11*n+16 ≤ B+47+n) :
    n = 11 ∧ t = 6 := by omega

/-- The six noncentre high grades must attain their upper bounds. -/
theorem nine_x_equality {B nines : ℕ}
    (hraw : B ≤ 25 + 6*8 + nines) (hpop : nines ≤ 6)
    (hfloor : 74+5 ≤ B) : nines = 6 := by omega

/-- The two original spokes exhaust the spoke deficit. -/
theorem nine_x_exact_spokes {u : ℕ}
    (hkeep : 2 ≤ u) (hcap : 74 + u ≤ 14 + 20 + 42) :
    u = 2 := by omega

/-- Appending a nonbare neighbour to a grade-nine spoke is impossible.
The last input uses the repeated bare contact at a different spoke,
forced by five selected X when the centre is present. -/
theorem spoke_nonbare_extra_impossible {n t B centre O : ℕ}
    (hn : 10 ≤ n) (hmax : n ≤ 11)
    (hwidth : t + 20 ≤ 4 + 2*n)
    (hc : centre ≤ 1)
    (hraw : B ≤ 5*n + 4*t + centre)
    (hfloor : 11*n + O ≤ B + 47)
    (hroot : 17 ≤ O+n)
    (hpair : n = 11 → t = 6 → centre = 1 → 7 ≤ O) :
    False := by omega

theorem centre_ordinary_contradiction {priv total : ℕ}
    (hpriv : priv ≤ 6+2*4)
    (hlower : 2*57+8 ≤ total+priv)
    (hupper : total ≤ 6*9+4*13) : False := by omega

#print axioms grade_ten_needs_four_highs
#print axioms centre_no_eleven
#print axioms centre_spokes
#print axioms spoke_without_nine_x_centre_present
#print axioms spoke_without_nine_x_centre_absent
#print axioms nine_x_needs_width_six
#print axioms nine_x_equality
#print axioms nine_x_exact_spokes
#print axioms spoke_nonbare_extra_impossible
#print axioms centre_ordinary_contradiction

end Erdos151.Order67.RankElevenLastShape
