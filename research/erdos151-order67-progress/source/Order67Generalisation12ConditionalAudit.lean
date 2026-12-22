import Order67G11Q55Historical
import Order67G11TwoStage
import Order67G11WideClosed
import Order67G11Thirteen
import Lean.Util.CollectAxioms

/-! Check every declaration in the project modules and the upstream
reductions imported by the two physical stages, including private declarations. -/
open Lean Elab Command
set_option maxHeartbeats 0
set_option maxRecDepth 16000

run_cmd do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut checked := 0
  let mut modules := 0
  for mod in env.header.moduleNames do
    unless ["Order67", "ResidualComparison", "RootedSpokeExtension", "OMAReductions."].any
        (fun prefixName => mod.toString.startsWith prefixName) do continue
    let some idx := env.getModuleIdx? mod | throwError "Missing module {mod}"
    let data := env.header.moduleData[idx.toNat]!
    IO.println s!"MODULE {mod} {data.constNames.size}"
    modules := modules + 1
    for decl in data.constNames do
      for ax in ← collectAxioms decl do
        unless allowed.contains ax do
          throwError "Unexpected axiom {ax} in {decl}"
      checked := checked + 1
  IO.println s!"VERIFIED {modules} modules and {checked} constants"

open Erdos151.Order67
#check safe_fourteen_of_at_most_thirteen_high
#check transversal_of_at_most_thirteen_high
#check safe_fourteen_of_at_most_fourteen_high
#check transversal_of_at_most_fourteen_high
#check safe_fourteen_thirteen_high_two_stage
#check transversal_thirteen_high_two_stage
#check safe_fourteen_thirteen_high_via_two_stage
#check transversal_thirteen_high_via_two_stage
#check safe_fourteen_thirteen_high_wide
#check transversal_thirteen_high_wide
#check safe_fourteen_thirteen_high_via_wide
#check transversal_thirteen_high_via_wide
#check safe_fourteen_of_degree_ten_case
#check G11.ceiling52
#check G11.raw_rows60
#check G11.raw_rows67
#check G11.two_stage_ceiling59
#check G11.two_stage_exclude67
#check G11.wide_rows60
#check G11.wide_weighted
#check G11.table11_sound
#check G11.table31_sound
#check G11.table12_sound
#check G11.top_exclusion
#check Generalisation12.Luna.shared_root_exists
#check Generalisation12.Luna.marked_original_ne_one
#check Generalisation12.Luna.total_charge_nonneg
#check Generalisation12.Luna.local_score_le
#check Generalisation12.Luna.physical_exclusion
#check Generalisation12.Luna.exclude60
#check Generalisation12.Luna.ceiling59
#check Generalisation12.Luna.exclude67
#check Generalisation12.Luna.scaledPotential_prune_gap
#check Generalisation12.Luna.forbidden_budget_cap10
#check Generalisation12.Luna.q55_forbidden_edge_count_le167
#check Generalisation12.Luna.weightedRows_of_reduced
#check Generalisation12.Luna.extend_rows
#check Generalisation12.Luna.ceiling59_of_wide
#check Generalisation12.Luna.wide_exclude67
#check G12.contactFloor_le_lambdaSum_stage
#check G12.contact_score_bounds_stage
#check Generalisation12.Luna.sum_g12_root_score200_nonneg
#check G11.q55_weighted_bounds
#check G11.q55_historical_coordinates
#check G11.q55_historical_floor

#print axioms safe_fourteen_of_at_most_thirteen_high
#print axioms transversal_of_at_most_thirteen_high
#print axioms safe_fourteen_of_at_most_fourteen_high
#print axioms transversal_of_at_most_fourteen_high
#print axioms safe_fourteen_thirteen_high_two_stage
#print axioms transversal_thirteen_high_two_stage
#print axioms safe_fourteen_thirteen_high_via_two_stage
#print axioms transversal_thirteen_high_via_two_stage
#print axioms safe_fourteen_thirteen_high_wide
#print axioms transversal_thirteen_high_wide
#print axioms safe_fourteen_thirteen_high_via_wide
#print axioms transversal_thirteen_high_via_wide
#print axioms safe_fourteen_of_degree_ten_case
#print axioms G11.ceiling52
#print axioms G11.raw_rows60
#print axioms G11.raw_rows67
#print axioms G11.two_stage_ceiling59
#print axioms G11.two_stage_exclude67
#print axioms G11.wide_rows60
#print axioms G11.wide_weighted
#print axioms G11.table11_sound
#print axioms G11.table31_sound
#print axioms G11.table12_sound
#print axioms G11.top_exclusion
#print axioms Generalisation12.Luna.shared_root_exists
#print axioms Generalisation12.Luna.marked_original_ne_one
#print axioms Generalisation12.Luna.total_charge_nonneg
#print axioms Generalisation12.Luna.local_score_le
#print axioms Generalisation12.Luna.physical_exclusion
#print axioms Generalisation12.Luna.exclude60
#print axioms Generalisation12.Luna.ceiling59
#print axioms Generalisation12.Luna.exclude67
#print axioms Generalisation12.Luna.scaledPotential_prune_gap
#print axioms Generalisation12.Luna.forbidden_budget_cap10
#print axioms Generalisation12.Luna.q55_forbidden_edge_count_le167
#print axioms Generalisation12.Luna.weightedRows_of_reduced
#print axioms Generalisation12.Luna.extend_rows
#print axioms Generalisation12.Luna.ceiling59_of_wide
#print axioms Generalisation12.Luna.wide_exclude67
#print axioms G12.contactFloor_le_lambdaSum_stage
#print axioms G12.contact_score_bounds_stage
#print axioms Generalisation12.Luna.sum_g12_root_score200_nonneg
#print axioms G11.q55_weighted_bounds
#print axioms G11.q55_historical_coordinates
#print axioms G11.q55_historical_floor

#print Generalisation12.Luna.ChildClass
#print Generalisation12.Luna.Ceiling
#print Generalisation12.Luna.WeightedRows
#print G12.rawStage60
#print G12.rawStage67
#print G12.rawFloor
#print G11.Table.Sound
