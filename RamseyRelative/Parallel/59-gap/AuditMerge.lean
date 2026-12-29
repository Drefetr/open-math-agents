import DegreeBound
import Audit59

/-! Read the full construction and inspect the public declarations. -/
namespace Erdos151.RamseyRelative.Gap

#print Realized
#print Maximum
#print M
#print WithSquare
#print Critical
#print Block
#print Witness
#print matching
#print field
#print redirect
#print leftRow
#print mergeRow
#print budget
#print cubic

-- Block.lean
#check card_labels
#print axioms card_labels
#check card_indices
#print axioms card_indices
#check index_set
#print axioms index_set
#check block_order
#print axioms block_order
#check double_lower
#print axioms double_lower

-- Critical.lean
#check critical_maximum
#print axioms critical_maximum

-- Prepare.lean
#check first_block
#print axioms first_block
#check second_block
#print axioms second_block

-- Matching.lean
#check field_shape
#print axioms field_shape
#check refill
#print axioms refill

-- PortBound.lean
#check port_shape
#print axioms port_shape
#check port_bound
#print axioms port_bound

-- MergeRows.lean
#check merge_rows
#print axioms merge_rows

-- Merge.lean
#check merge_bound
#print axioms merge_bound
#check merge_good
#print axioms merge_good
#check merge_order
#print axioms merge_order
#check merge_blocks
#print axioms merge_blocks

-- Balanced.lean
#check balanced_square
#print axioms balanced_square
#check two_block
#print axioms two_block
#check two_block_iterated
#print axioms two_block_iterated
#check two_block_witness
#print axioms two_block_witness
#check two_block_threshold
#print axioms two_block_threshold

-- Budget.lean
#check merge_credit
#print axioms merge_credit
#check budget_gap
#print axioms budget_gap
#check budget_repair
#print axioms budget_repair
#check closed_budget
#print axioms closed_budget
#check budget_tight
#print axioms budget_tight
#check budget_missed_top
#print axioms budget_missed_top

-- DegreeBound.lean
#check at_most_six_cubic
#print axioms at_most_six_cubic

end Erdos151.RamseyRelative.Gap
