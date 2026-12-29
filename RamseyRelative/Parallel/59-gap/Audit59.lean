import Extremal
import Signed

/-! Signatures and transitive dependencies of every public theorem. -/
namespace Erdos151.RamseyRelative.Gap

#print Erdos151.RamseyRelative.Triple.Good
#print Realized
#print Maximum
#print M
#print Square
#print WithSquare
#print Forces
#print R3
#print closed
#print outside
#print Erdos151.RamseyRelative.DegreeThree.Side
#print centres

-- Maximum.lean
#check realized_zero
#print axioms realized_zero
#check order_upper
#print axioms order_upper
#check maximum_exists
#print axioms maximum_exists
#check maximum
#print axioms maximum

-- Transport.lean
#check card_image
#print axioms card_image
#check independent_image
#print axioms independent_image
#check induced_good
#print axioms induced_good
#check select_card
#print axioms select_card
#check realized_subset
#print axioms realized_subset
#check trim
#print axioms trim

-- Counting.lean
#check card_empty
#print axioms card_empty
#check card_union
#print axioms card_union
#check overlap_card
#print axioms overlap_card
#check card_comp
#print axioms card_comp
#check card_insert_le
#print axioms card_insert_le
#check fill
#print axioms fill

-- Low.lean
#check low_bound
#print axioms low_bound

-- Seed.lean
#check seed
#print axioms seed

-- Expose.lean
#check labels_injective
#print axioms labels_injective
#check labels_surjective
#print axioms labels_surjective
#check expose_adj
#print axioms expose_adj
#check expose
#print axioms expose
#check output_square
#print axioms output_square
#check square_step
#print axioms square_step
#check high_step
#print axioms high_step

-- Gap.lean
#check forget_square
#print axioms forget_square
#check trim_square
#print axioms trim_square
#check iterate_square
#print axioms iterate_square
#check linear_family
#print axioms linear_family
#check four_point
#print axioms four_point
#check realized_step
#print axioms realized_step
#check realized_iterate
#print axioms realized_iterate
#check maximum_step
#print axioms maximum_step
#check ramsey_gap
#print axioms ramsey_gap
#check iterated_gap
#print axioms iterated_gap
#check linear_lower
#print axioms linear_lower

-- Threshold.lean
#check realized_iff
#print axioms realized_iff
#check threshold_iff
#print axioms threshold_iff
#check threshold_gap
#print axioms threshold_gap

-- Bridge.lean
#check outside_cap
#print axioms outside_cap
#check independent_repair
#print axioms independent_repair
#check closed_cost
#print axioms closed_cost
#check closed_lower
#print axioms closed_lower
#check closed_tight
#print axioms closed_tight
#check low_repair
#print axioms low_repair
#check minimum_degree
#print axioms minimum_degree
#check degree_three
#print axioms degree_three
#check common_neighbour
#print axioms common_neighbour

-- Extremal.lean
#check missed_top
#print axioms missed_top
#check tight_missed_top
#print axioms tight_missed_top

-- Signed.lean
#check side_realized
#print axioms side_realized
#check side_extreme
#print axioms side_extreme
#check pair_cap
#print axioms pair_cap
#check pair_count
#print axioms pair_count
#check signed_pair
#print axioms signed_pair

end Erdos151.RamseyRelative.Gap
