import LowerTrace
import Deletion
import Exchange
import Pivot

/-! Fresh import of the isolated dependency graph. -/
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Components
open Erdos151.RamseyRelative.Direct

#check odd_colours
#print axioms odd_colours
#check blocked_points_avoided
#print axioms blocked_points_avoided
#check force_points
#print axioms force_points
#check lower_obstruction
#print axioms lower_obstruction

#check weight_nil
#print axioms weight_nil
#check weight_cons
#print axioms weight_cons
#check weight_append
#print axioms weight_append
#check weight_map
#print axioms weight_map
#check weight_mono
#print axioms weight_mono
#check weight_union_le
#print axioms weight_union_le
#check weight_insert
#print axioms weight_insert
#check Enumeration.mono
#print axioms Enumeration.mono
#check Enumeration.union_le
#print axioms Enumeration.union_le
#check Enumeration.counts
#print axioms Enumeration.counts
#check Enumeration.card_sum
#print axioms Enumeration.card_sum

#check adj_symm
#print axioms adj_symm
#check adj_irr
#print axioms adj_irr
#check neighbours_independent
#print axioms neighbours_independent
#check degree_y
#print axioms degree_y
#check degree_v
#print axioms degree_v
#check pairYV_independent
#print axioms pairYV_independent
#check card_pairYV
#print axioms card_pairYV
#check independent_iff
#print axioms independent_iff
#check cap_iff
#print axioms cap_iff
#check triangle_iff
#print axioms triangle_iff
#check fits_of_graph
#print axioms fits_of_graph
#check row_neighbours_independent
#print axioms row_neighbours_independent
#check row_degree
#print axioms row_degree
#check y_bound
#print axioms y_bound
#check v_bound
#print axioms v_bound
#check pair_hits_tops
#print axioms pair_hits_tops

#check two_colour_union
#print axioms two_colour_union
#check rows_outside
#print axioms rows_outside
#check rows_support
#print axioms rows_support
#check support_bound
#print axioms support_bound
#check no_fit
#print axioms no_fit
#check no_extension
#print axioms no_extension
#check force_both
#print axioms force_both
#check large_of_witnesses
#print axioms large_of_witnesses
#check witness_obstruction
#print axioms witness_obstruction

#check lower_hit
#print axioms lower_hit
#check lower_trace_obstruction
#print axioms lower_trace_obstruction

#check outside_edit
#print axioms outside_edit
#check large_restrict
#print axioms large_restrict
#check no_single_deletion
#print axioms no_single_deletion
