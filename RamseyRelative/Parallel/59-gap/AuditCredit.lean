import FourDegrees
import AuditMerge

/-! Public interface and dependency audit for the strengthened budgets. -/
namespace Erdos151.RamseyRelative.Gap

#print Triple.Good
#print Realized
#print Maximum
#print M
#print budget

-- Translate.lean
#print circulant
#check circulant_shape
#print axioms circulant_shape
#check translate_zero
#print axioms translate_zero

-- CapCheck.lean
#print clearRow
#print capTest
#print checkZero
#check capTest_sound
#print axioms capTest_sound
#check checked_cap
#print axioms checked_cap
#check exact_row
#print axioms exact_row

-- Circulants.lean
#print steps13
#print steps35
#check test13
#print axioms test13
#check thirteen_good
#print axioms thirteen_good
#check thirteen_exact
#print axioms thirteen_exact
#check thirteen_lower
#print axioms thirteen_lower
#check test35
#print axioms test35
#check thirtyFive_good
#print axioms thirtyFive_good
#check thirtyFive_exact
#print axioms thirtyFive_exact
#check thirtyFive_lower
#print axioms thirtyFive_lower

-- Strengthened.lean
#print seedOrder
#print strongBudget
#check seed_lower
#print axioms seed_lower
#check budget_le_strong
#print axioms budget_le_strong
#check strong_gap
#print axioms strong_gap
#check strong_middle
#print axioms strong_middle
#check strong_large
#print axioms strong_large
#check strong_four
#print axioms strong_four
#check strong_eight
#print axioms strong_eight
#check gap_four
#print axioms gap_four
#check gap_eight
#print axioms gap_eight
#check strong_repair
#print axioms strong_repair
#check one_short
#print axioms one_short
#check strong_closed
#print axioms strong_closed
#check strong_tight
#print axioms strong_tight
#check strong_missed_top
#print axioms strong_missed_top

-- FourDegrees.lean
#check independent_degree_sum
#print axioms independent_degree_sum
#check degree_sum_four
#print axioms degree_sum_four
#check fourth_degree
#print axioms fourth_degree
#check degree_sum_eight
#print axioms degree_sum_eight

end Erdos151.RamseyRelative.Gap
