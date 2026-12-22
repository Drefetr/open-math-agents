import order67_lean.witness.Boundary

/-! Inspect the signatures and the transitive axioms in a separate Lean process. -/
open Erdos151.Order67.WitnessCore

#check noncolourable_inherited_iff
#check terminal_iff_hit
#check restore_vertex
#check split_of_le_seven
#check minimum_positive_degree
#check lowSupport
#check order_bounds
#check floor_add_highCount67
#check colourable_of_few_lows
#check good_on_subset
#check orderFloor_iff_few_lows

-- Basic
#print axioms support
#print axioms restrict
#print axioms inherited
#print axioms OneInside
#print axioms Split
-- Restriction
#print axioms Supported
#print axioms live
#print axioms support_nonempty
#print axioms sub_inherited_iff
#print axioms surviving_iff
#print axioms support_sub_active
#print axioms active_iff
#print axioms live_subset
#print axioms live_mono
#print axioms live_all
#print axioms supported_live
#print axioms sub_own_support
#print axioms inherited_pull_iff
#print axioms noncolourable_inherited_iff
#print axioms colourable_iff_live_empty
#print axioms terminal_iff_hit
#print axioms colourable_compl_iff_hit
-- Counting
#print axioms order
#print axioms OrderFloor
#print axioms LowSupport
#print axioms lowsIn
#print axioms orderFloor_iff_of_witness_iff
#print axioms support_iff_degree_pos
#print axioms order_le_supportSize
#print axioms active_low_of
#print axioms supportSize_add_highCount_of
#print axioms order_le_lowsIn
#print axioms add_highCount_of_witness
#print axioms colourable_of_few_lows_of
#print axioms terminal_of_tight_floor
-- Restore
#print axioms withoutVertex
#print axioms restore_vertex
#print axioms colourable_without_vertex
#print axioms no_split
-- SmallLink
#print axioms TriangleFreeOn
#print axioms split_of_le_seven
-- Core
#print axioms link_triangleFree
#print axioms minimum_degree
#print axioms minimum_positive_degree
#print axioms witness_degree
#print axioms live_degree
#print axioms active_degree
#print axioms degree_add_bare
#print axioms lowSupport
#print axioms active_low
#print axioms order_bounds
#print axioms floor_add_highCount
#print axioms floor_add_highCount67
#print axioms colourable_of_few_lows
#print axioms orderFloor_iff_few_lows
#print axioms good_on_subset
-- Cycle
#print axioms Tests.wheel
#print axioms Tests.alternate
#print axioms Tests.wheel_free
#print axioms Tests.hub_degree
#print axioms Tests.cycle_split
#print axioms Tests.cycle_requires_exception
#print axioms Tests.constant_fails
-- Boundary
#print axioms Tests.empty_restriction
#print axioms Tests.triangle
#print axioms Tests.pair
#print axioms Tests.outside_completion
#print axioms Tests.isolate
#print axioms Tests.cycle_restore
#print axioms Tests.wheel_not_minimal
