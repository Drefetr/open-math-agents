import Order67G11
import Order67G11Live
import Order67G11CoreSix
import Order67G11LeafPaymentAverage
import Order67G11ResidualWeight
import Order67G11TwentyTables
import Order67G11RemovalBound
import Order67G11RemovalCaps
import Order67G11TriangleSevenCoverage
import Order67G11TwentyOneTables
import Order67G11TwentyOneColour
import Order67G11PoolPath
import Order67G11AnchorRoot
import Order67G11MarkedAnchor
import Order67G11AnchorTwelve
import Order67G11Q55Historical
import Order67G11ActiveFourContacts
import Order67G11TwentyTwoColour
import Order67G11DynamicCount
import Order67G11PoolEnergy
import Order67G11AnchorTen
import Order67G11PairLower
import Lean.Util.CollectAxioms

/-! Check every declaration in the project modules and the upstream
reductions imported by the original-graph proofs, including private declarations. -/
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
#check safe_fourteen_of_at_most_fifteen_high
#check transversal_of_at_most_fifteen_high
#check safe_fourteen_of_at_most_sixteen_high
#check transversal_of_at_most_sixteen_high
#check safe_fourteen_of_at_most_seventeen_high
#check transversal_of_at_most_seventeen_high
#check safe_fourteen_of_at_most_eighteen_high
#check transversal_of_at_most_eighteen_high
#check safe_fourteen_of_at_most_nineteen_high
#check transversal_of_at_most_nineteen_high
#check safe_fourteen_of_at_most_twenty_high
#check transversal_of_at_most_twenty_high
#check safe_fourteen_of_at_most_twenty_one_high
#check transversal_of_at_most_twenty_one_high
#check safe_fourteen_of_at_most_twenty_two_high
#check transversal_of_at_most_twenty_two_high
#check safe_fourteen_of_at_most_twenty_three_high
#check transversal_of_at_most_twenty_three_high
#check safe_fourteen_of_at_most_twenty_four_high
#check transversal_of_at_most_twenty_four_high
#check safe_fourteen_of_at_most_twenty_six_high_three_heavy
#check transversal_of_at_most_twenty_six_high_three_heavy
#check safe_fourteen_of_at_most_twenty_six_high_four_heavy
#check transversal_of_at_most_twenty_six_high_four_heavy
#check G11.Quad.exclude26
#check G11.Quad.all_checks
#check safe_fourteen_of_at_most_twenty_six_high_five_heavy
#check transversal_of_at_most_twenty_six_high_five_heavy
#check G11.Quint.exclude26
#check G11.Quint.all_checks
#check safe_fourteen_of_at_most_twenty_six_high_seven_heavy
#check transversal_of_at_most_twenty_six_high_seven_heavy
#check G11.Seven.exclude26
#check G11.Seven.all_checks
#check G11.Triple.exclude26
#check G11.Triple.coverage
#check G11.Triple.colour_coverage
#check G11.Triple.exclude_of_coverage
#check G11.Triple.Colour.exclude
#check G11.Triple.exclude
#check G11.Triple.ledger_extra
#check G11.Triple.paired_sum
#check G11.Triple.low_sum
#check G11.Triple.pay_high
#check G11.Triple.pay_low
#check G11.Triple.exchange_cost
#check G11.Triple.covers_low
#check G11.Triple.funds
#check G11.Repair.remaining
#check G11.Repair.reverse_six
#check G11.PrivatePath.actual
#check G11.PrivatePath.impossible_assignment
#check safe_fourteen_of_at_most_twenty_six_high_one_heavy
#check transversal_of_at_most_twenty_six_high_one_heavy
#check safe_fourteen_of_at_most_twenty_six_high_two_heavy
#check transversal_of_at_most_twenty_six_high_two_heavy
#check G11.Double.exclude26
#check G11.Double.coverage
#check G11.Double.colour_coverage
#check G11.Double.exclude_of_coverage
#check G11.Double.Colour.exclude
#check G11.Double.exclude
#check G11.Double.actual_eligible
#check G11.Double.small_requirement
#check G11.Double.conditions
#check G11.Double.ledger_extra
#check G11.Double.total_missed
#check G11.Frontier.ten_debit
#check G11.Frontier.ten_clip
#check G11.Frontier.bad_cap
#check G11.Double.supply
#check G11.unclipped_price_bound
#check G11.Three.next_floor
#check G11.Three.Repairs.budget
#check G11.Three.contact_floor
#check G11.Three.exists_assignment_four
#check G11.Three.Assignment.of_next
#check G11.Frontier.path_bound
#check G11.TwentyFive.sum_local
#check G11.TwentyFive.lower_of_ledger
#check G11.Frontier.large_requirement
#check safe_fourteen_of_at_most_twenty_nine_high_width
#check transversal_of_at_most_twenty_nine_high_width
#check safe_fourteen_of_at_most_twenty_nine_high_local
#check transversal_of_at_most_twenty_nine_high_local
#check safe_fourteen_of_at_most_twenty_nine_high_indepNum_ten
#check transversal_of_at_most_twenty_nine_high_indepNum_ten
#check G11.Frontier.exclude26
#check G11.Frontier.Rank.exclude29
#check G11.Frontier.coverage
#check G11.Frontier.colour_coverage
#check G11.Frontier.Rank.coverage
#check G11.Frontier.Rank.colour_coverage
#check G11.Frontier.one_requirement
#check G11.Frontier.marked_noncolourable
#check G11.Frontier.exclude_of_coverage
#check G11.Frontier.contact_one
#check G11.Frontier.contact_rank
#check G11.Frontier.local_width
#check G11.Frontier.ten_one
#check G11.Frontier.ten_none
#check G11.Frontier.ten_bound
#check G11.PureAnchor.Ten.Root.contact_gain
#check G11.TwentyFive.Valid.fewer
#check G11.TwentyFive.Colour.Valid.fewer
#check G11.Frontier.no_heavy
#check safe_fourteen_of_at_most_twenty_five_high
#check transversal_of_at_most_twenty_five_high
#check G11.TwentyFive.exclude67
#check G11.TwentyFive.coverage
#check G11.TwentyFive.one_requirement
#check G11.TwentyFive.marked_noncolourable
#check G11.TwentyFive.contact_lower
#check G11.TwentyFive.Clip.ledger_extra
#check G11.TwentyFive.exclude
#check G11.Pair.leaf_fits
#check G11.Pair.weight_bound
#check G11.Pair.odd_67
#check G11.Pair.square_67
#check G11.Pair.odd_66
#check G11.PureAnchor.Ten.pure_ten_four
#check G11.PureAnchor.Ten.pure_ten_clipped
#check G11.PureAnchor.Eleven.small_clipped
#check G11.PureAnchor.Eleven.large_contact
#check G11.PureAnchor.TwelveClip.twelve_clipped
#check G11Core.Surge.all_covered
#check G11Core.Surge.small
#check G11Core.Surge.middle
#check G11Core.Surge.late
#check G11.TwentyFour.exclude67
#check G11.TwentyFour.one_requirement
#check G11.TwentyFour.marked_noncolourable
#check G11.TwentyFour.contact_lower
#check G11.TwentyFour.coversA
#check G11.TwentyFour.coversB
#check G11.TwentyFour.coversC
#check G11.TwentyFour.coversD
#check G11.TwentyFour.coversE
#check G11.TwentyFour.Clip.ledger
#check G11.TwentyFour.minLink_le
#check G11.TwentyFour.moment
#check G11.TwentyFour.three_times
#check G11.exists_spare
#check G11.PureAnchor.eleven_floor
#check G11.PureAnchor.twelve_floor
#check G11.PureAnchor.small_defect
#check G11.PureAnchor.large_defect
#check G11.PureAnchor.Ten.floor_nine
#check G11.ZeroAtlas.covers
#check G11.ZeroCover.paid_entry
#check G11.ZeroCover.valid
#check G11.ZeroCover.find_six
#check G11Core.Tide.all_covered
#check G11Core.Tide.first_reach
#check G11Core.Tide.solve_le
#check G11Core.Tide.paid_of_sweep
#check G11Core.dense_five_of_live
#check G11.TwentyThree.one_requirement
#check G11.TwentyThree.exclude67
#check G11.TwentyThree.coversA
#check G11.TwentyThree.coversC
#check G11.TwentyThree.coversD
#check G11.TwentyThree.coversE
#check G11.TwentyThree.marked_noncolourable
#check G11.TwentyThree.priced
#check G11.TwentyThree.small_child
#check G11.Pure.ledger
#check G11.pure_allowance
#check G11.mixed_clipped_remaining
#check G11Core.Flow.all_covered
#check G11Core.Flow.first_reach
#check G11Core.Flow.solve_le
#check G11Core.Flow.paid_of_sweep
#check G11Core.live_minimum_eight
#check G11Core.live_drop_eight
#check G11Core.live_dense_eight
#check G11Core.Critical.no_all_light_diamond
#check G11Core.Critical.excess_six
#check G11Core.Critical.eighty_seven
#check G11Core.Critical.excess_eight
#check G11Core.Critical.eighty_eight
#check G11Core.Critical.excess_density
#check G11Core.leaf_pool_step
#check G11Core.residualW_leaf_lower
#check G11.TwentyTwo.one_requirement
#check G11.TwentyTwo.exclude67
#check G11.TwentyTwo.coversA
#check G11.TwentyTwo.coversB
#check G11.TwentyTwo.coversC
#check G11.TwentyTwo.coversD
#check G11.TwentyTwo.coversE
#check G11.TwentyTwo.table22_sound
#check G11.marked_anchor_limits
#check G11Core.Dynamic.solve_le
#check G11Core.Dynamic.alternatives
#check G11Core.Dynamic.checked_of_guided
#check G11Core.Dynamic.verifiedA
#check G11Core.Dynamic.verifiedB
#check G11Core.Dynamic.verifiedC
#check G11Core.Dynamic.verifiedD
#check G11Core.pool_bound
#check G11.TwentyOne.one_requirement
#check G11.TwentyOne.exclude67
#check G11.TwentyOne.coversA
#check G11.TwentyOne.coversB
#check G11.TwentyOne.coversC
#check G11.TwentyOne.coversD
#check G11.TwentyOne.coversE
#check G11.Twenty.marked_noncolourable
#check G11.Twenty.one_requirement
#check G11.Twenty.exclude67
#check G11.Twenty.coversA
#check G11.Twenty.coversB
#check G11.Twenty.coversC
#check G11.Twenty.coversD
#check G11.Twenty.coversE
#check G11Core.Critical.twenty_one
#check G11Core.Critical.eighty_five
#check G11.anchor_limits
#check G11.retained_anchor_limits
#check G11Core.live_eight_three
#check G11.TwentyTwo.marked_noncolourable
#check G11Core.dynamicCount_le
#check G11Core.internal_loss
#check G11Core.pool_energy_drop
#check G11.six_anchor_equality
#check G11Core.Critical.excess_four_of_max_nine
#check G11Core.Critical.excess_four_of_twenty_one
#check G11Core.Excess.high_total
#check G11Core.Critical.eighty_six
#check G11Core.pool_lower
#check G11Core.pool_step
#check G11Core.residualW_width_lower
#check G11Core.offers_cancellation
#check G11.TwentyOne.marked_noncolourable
#check G11.TwentyOne.table21_sound
#check G11Core.liveEnergy_drop
#check G11Core.eligible_drop
#check G11Core.liveWeight_drop
#check G11Core.exists_removal
#check G11Core.removal_caps
#check G11Core.removal_bound
#check G11Core.Critical.twenty
#check G11Core.Critical.eighty_one
#check G11.Twenty.table20_sound
#check G11Core.Critical.nineteen
#check G11Core.Critical.seventy_seven
#check G11Core.Critical.cut_eight
#check G11Core.good_of_live_empty
#check G11Core.residualW_lower
#check G11.Nineteen.marked_noncolourable
#check G11.Nineteen.priced
#check G11.Nineteen.choose_region
#check G11.Band.exclude
#check G11.TriangleSeven.lift826
#check G11.TriangleSeven.lift8
#check G11.TriangleSeven.seven67
#check G11.lifted67
#check G11.Eighteen.marked_noncolourable
#check G11.Seventeen.exclude60
#check G11.Sixteen.exclude60
#check G11.Seventeen.marked_noncolourable
#check G11.Fifteen.exclude60
#check G11.ceiling52
#check G11.ceiling59
#check G11.wide_weighted
#check safe_fourteen_thirteen_high_two_stage
#check transversal_thirteen_high_two_stage
#check safe_fourteen_thirteen_high_via_two_stage
#check transversal_thirteen_high_via_two_stage
#check safe_fourteen_thirteen_high_wide
#check transversal_thirteen_high_wide
#check safe_fourteen_thirteen_high_via_wide
#check transversal_thirteen_high_via_wide
#check safe_fourteen_of_degree_ten_case
#check G11.raw_rows60
#check G11.raw_rows67
#check G11.two_stage_ceiling59
#check G11.two_stage_exclude67
#check G11.wide_rows60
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
#check G11.q55_weighted_bounds
#check G11.q55_historical_coordinates
#check G11.q55_historical_floor
#check G11.SixAnchor.impossible
#check G11.anchor_twelve_limit
#print axioms safe_fourteen_of_at_most_thirteen_high
#print axioms transversal_of_at_most_thirteen_high
#print axioms safe_fourteen_of_at_most_fourteen_high
#print axioms transversal_of_at_most_fourteen_high
#print axioms safe_fourteen_of_at_most_fifteen_high
#print axioms transversal_of_at_most_fifteen_high
#print axioms safe_fourteen_of_at_most_sixteen_high
#print axioms transversal_of_at_most_sixteen_high
#print axioms safe_fourteen_of_at_most_seventeen_high
#print axioms transversal_of_at_most_seventeen_high
#print axioms safe_fourteen_of_at_most_eighteen_high
#print axioms transversal_of_at_most_eighteen_high
#print axioms safe_fourteen_of_at_most_nineteen_high
#print axioms transversal_of_at_most_nineteen_high
#print axioms safe_fourteen_of_at_most_twenty_high
#print axioms transversal_of_at_most_twenty_high
#print axioms safe_fourteen_of_at_most_twenty_one_high
#print axioms transversal_of_at_most_twenty_one_high
#print axioms safe_fourteen_of_at_most_twenty_two_high
#print axioms transversal_of_at_most_twenty_two_high
#print axioms safe_fourteen_of_at_most_twenty_three_high
#print axioms transversal_of_at_most_twenty_three_high
#print axioms safe_fourteen_of_at_most_twenty_four_high
#print axioms transversal_of_at_most_twenty_four_high
#print axioms safe_fourteen_of_at_most_twenty_six_high_three_heavy
#print axioms transversal_of_at_most_twenty_six_high_three_heavy
#print axioms safe_fourteen_of_at_most_twenty_six_high_four_heavy
#print axioms transversal_of_at_most_twenty_six_high_four_heavy
#print axioms G11.Quad.exclude26
#print axioms G11.Quad.all_checks
#print axioms safe_fourteen_of_at_most_twenty_six_high_five_heavy
#print axioms transversal_of_at_most_twenty_six_high_five_heavy
#print axioms G11.Quint.exclude26
#print axioms G11.Quint.all_checks
#print axioms safe_fourteen_of_at_most_twenty_six_high_seven_heavy
#print axioms transversal_of_at_most_twenty_six_high_seven_heavy
#print axioms G11.Seven.exclude26
#print axioms G11.Seven.all_checks
#print axioms G11.Triple.exclude26
#print axioms G11.Triple.coverage
#print axioms G11.Triple.colour_coverage
#print axioms G11.Triple.exclude_of_coverage
#print axioms G11.Triple.Colour.exclude
#print axioms G11.Triple.exclude
#print axioms G11.Triple.ledger_extra
#print axioms G11.Triple.paired_sum
#print axioms G11.Triple.low_sum
#print axioms G11.Triple.pay_high
#print axioms G11.Triple.pay_low
#print axioms G11.Triple.exchange_cost
#print axioms G11.Triple.covers_low
#print axioms G11.Triple.funds
#print axioms G11.Repair.remaining
#print axioms G11.Repair.reverse_six
#print axioms G11.PrivatePath.actual
#print axioms G11.PrivatePath.impossible_assignment
#print axioms safe_fourteen_of_at_most_twenty_six_high_one_heavy
#print axioms transversal_of_at_most_twenty_six_high_one_heavy
#print axioms safe_fourteen_of_at_most_twenty_six_high_two_heavy
#print axioms transversal_of_at_most_twenty_six_high_two_heavy
#print axioms G11.Double.exclude26
#print axioms G11.Double.coverage
#print axioms G11.Double.colour_coverage
#print axioms G11.Double.exclude_of_coverage
#print axioms G11.Double.Colour.exclude
#print axioms G11.Double.exclude
#print axioms G11.Double.actual_eligible
#print axioms G11.Double.small_requirement
#print axioms G11.Double.conditions
#print axioms G11.Double.ledger_extra
#print axioms G11.Double.total_missed
#print axioms G11.Frontier.ten_debit
#print axioms G11.Frontier.ten_clip
#print axioms G11.Frontier.bad_cap
#print axioms G11.Double.supply
#print axioms G11.unclipped_price_bound
#print axioms G11.Three.next_floor
#print axioms G11.Three.Repairs.budget
#print axioms G11.Three.contact_floor
#print axioms G11.Three.exists_assignment_four
#print axioms G11.Three.Assignment.of_next
#print axioms G11.Frontier.path_bound
#print axioms G11.TwentyFive.sum_local
#print axioms G11.TwentyFive.lower_of_ledger
#print axioms G11.Frontier.large_requirement
#print axioms safe_fourteen_of_at_most_twenty_nine_high_width
#print axioms transversal_of_at_most_twenty_nine_high_width
#print axioms safe_fourteen_of_at_most_twenty_nine_high_local
#print axioms transversal_of_at_most_twenty_nine_high_local
#print axioms safe_fourteen_of_at_most_twenty_nine_high_indepNum_ten
#print axioms transversal_of_at_most_twenty_nine_high_indepNum_ten
#print axioms G11.Frontier.exclude26
#print axioms G11.Frontier.Rank.exclude29
#print axioms G11.Frontier.coverage
#print axioms G11.Frontier.colour_coverage
#print axioms G11.Frontier.Rank.coverage
#print axioms G11.Frontier.Rank.colour_coverage
#print axioms G11.Frontier.one_requirement
#print axioms G11.Frontier.marked_noncolourable
#print axioms G11.Frontier.exclude_of_coverage
#print axioms G11.Frontier.contact_one
#print axioms G11.Frontier.contact_rank
#print axioms G11.Frontier.local_width
#print axioms G11.Frontier.ten_one
#print axioms G11.Frontier.ten_none
#print axioms G11.Frontier.ten_bound
#print axioms G11.PureAnchor.Ten.Root.contact_gain
#print axioms G11.TwentyFive.Valid.fewer
#print axioms G11.TwentyFive.Colour.Valid.fewer
#print axioms G11.Frontier.no_heavy
#print axioms safe_fourteen_of_at_most_twenty_five_high
#print axioms transversal_of_at_most_twenty_five_high
#print axioms G11.TwentyFive.exclude67
#print axioms G11.TwentyFive.coverage
#print axioms G11.TwentyFive.one_requirement
#print axioms G11.TwentyFive.marked_noncolourable
#print axioms G11.TwentyFive.contact_lower
#print axioms G11.TwentyFive.Clip.ledger_extra
#print axioms G11.TwentyFive.exclude
#print axioms G11.Pair.leaf_fits
#print axioms G11.Pair.weight_bound
#print axioms G11.Pair.odd_67
#print axioms G11.Pair.square_67
#print axioms G11.Pair.odd_66
#print axioms G11.PureAnchor.Ten.pure_ten_four
#print axioms G11.PureAnchor.Ten.pure_ten_clipped
#print axioms G11.PureAnchor.Eleven.small_clipped
#print axioms G11.PureAnchor.Eleven.large_contact
#print axioms G11.PureAnchor.TwelveClip.twelve_clipped
#print axioms G11Core.Surge.all_covered
#print axioms G11Core.Surge.small
#print axioms G11Core.Surge.middle
#print axioms G11Core.Surge.late
#print axioms G11.TwentyFour.exclude67
#print axioms G11.TwentyFour.one_requirement
#print axioms G11.TwentyFour.marked_noncolourable
#print axioms G11.TwentyFour.contact_lower
#print axioms G11.TwentyFour.coversA
#print axioms G11.TwentyFour.coversB
#print axioms G11.TwentyFour.coversC
#print axioms G11.TwentyFour.coversD
#print axioms G11.TwentyFour.coversE
#print axioms G11.TwentyFour.Clip.ledger
#print axioms G11.TwentyFour.minLink_le
#print axioms G11.TwentyFour.moment
#print axioms G11.TwentyFour.three_times
#print axioms G11.exists_spare
#print axioms G11.PureAnchor.eleven_floor
#print axioms G11.PureAnchor.twelve_floor
#print axioms G11.PureAnchor.small_defect
#print axioms G11.PureAnchor.large_defect
#print axioms G11.PureAnchor.Ten.floor_nine
#print axioms G11.ZeroAtlas.covers
#print axioms G11.ZeroCover.paid_entry
#print axioms G11.ZeroCover.valid
#print axioms G11.ZeroCover.find_six
#print axioms G11Core.Tide.all_covered
#print axioms G11Core.Tide.first_reach
#print axioms G11Core.Tide.solve_le
#print axioms G11Core.Tide.paid_of_sweep
#print axioms G11Core.dense_five_of_live
#print axioms G11.TwentyThree.one_requirement
#print axioms G11.TwentyThree.exclude67
#print axioms G11.TwentyThree.coversA
#print axioms G11.TwentyThree.coversC
#print axioms G11.TwentyThree.coversD
#print axioms G11.TwentyThree.coversE
#print axioms G11.TwentyThree.marked_noncolourable
#print axioms G11.TwentyThree.priced
#print axioms G11.TwentyThree.small_child
#print axioms G11.Pure.ledger
#print axioms G11.pure_allowance
#print axioms G11.mixed_clipped_remaining
#print axioms G11Core.Flow.all_covered
#print axioms G11Core.Flow.first_reach
#print axioms G11Core.Flow.solve_le
#print axioms G11Core.Flow.paid_of_sweep
#print axioms G11Core.live_minimum_eight
#print axioms G11Core.live_drop_eight
#print axioms G11Core.live_dense_eight
#print axioms G11Core.Critical.no_all_light_diamond
#print axioms G11Core.Critical.excess_six
#print axioms G11Core.Critical.eighty_seven
#print axioms G11Core.Critical.excess_eight
#print axioms G11Core.Critical.eighty_eight
#print axioms G11Core.Critical.excess_density
#print axioms G11Core.leaf_pool_step
#print axioms G11Core.residualW_leaf_lower
#print axioms G11.TwentyTwo.one_requirement
#print axioms G11.TwentyTwo.exclude67
#print axioms G11.TwentyTwo.coversA
#print axioms G11.TwentyTwo.coversB
#print axioms G11.TwentyTwo.coversC
#print axioms G11.TwentyTwo.coversD
#print axioms G11.TwentyTwo.coversE
#print axioms G11.TwentyTwo.table22_sound
#print axioms G11.marked_anchor_limits
#print axioms G11Core.Dynamic.solve_le
#print axioms G11Core.Dynamic.alternatives
#print axioms G11Core.Dynamic.checked_of_guided
#print axioms G11Core.Dynamic.verifiedA
#print axioms G11Core.Dynamic.verifiedB
#print axioms G11Core.Dynamic.verifiedC
#print axioms G11Core.Dynamic.verifiedD
#print axioms G11Core.pool_bound
#print axioms G11.TwentyOne.one_requirement
#print axioms G11.TwentyOne.exclude67
#print axioms G11.TwentyOne.coversA
#print axioms G11.TwentyOne.coversB
#print axioms G11.TwentyOne.coversC
#print axioms G11.TwentyOne.coversD
#print axioms G11.TwentyOne.coversE
#print axioms G11.Twenty.marked_noncolourable
#print axioms G11.Twenty.one_requirement
#print axioms G11.Twenty.exclude67
#print axioms G11.Twenty.coversA
#print axioms G11.Twenty.coversB
#print axioms G11.Twenty.coversC
#print axioms G11.Twenty.coversD
#print axioms G11.Twenty.coversE
#print axioms G11Core.Critical.twenty_one
#print axioms G11Core.Critical.eighty_five
#print axioms G11.anchor_limits
#print axioms G11.retained_anchor_limits
#print axioms G11Core.live_eight_three
#print axioms G11.TwentyTwo.marked_noncolourable
#print axioms G11Core.dynamicCount_le
#print axioms G11Core.internal_loss
#print axioms G11Core.pool_energy_drop
#print axioms G11.six_anchor_equality
#print axioms G11Core.Critical.excess_four_of_max_nine
#print axioms G11Core.Critical.excess_four_of_twenty_one
#print axioms G11Core.Excess.high_total
#print axioms G11Core.Critical.eighty_six
#print axioms G11Core.pool_lower
#print axioms G11Core.pool_step
#print axioms G11Core.residualW_width_lower
#print axioms G11Core.offers_cancellation
#print axioms G11.TwentyOne.marked_noncolourable
#print axioms G11.TwentyOne.table21_sound
#print axioms G11Core.liveEnergy_drop
#print axioms G11Core.eligible_drop
#print axioms G11Core.liveWeight_drop
#print axioms G11Core.exists_removal
#print axioms G11Core.removal_caps
#print axioms G11Core.removal_bound
#print axioms G11Core.Critical.twenty
#print axioms G11Core.Critical.eighty_one
#print axioms G11.Twenty.table20_sound
#print axioms G11Core.Critical.nineteen
#print axioms G11Core.Critical.seventy_seven
#print axioms G11Core.Critical.cut_eight
#print axioms G11Core.good_of_live_empty
#print axioms G11Core.residualW_lower
#print axioms G11.Nineteen.marked_noncolourable
#print axioms G11.Nineteen.priced
#print axioms G11.Nineteen.choose_region
#print axioms G11.Band.exclude
#print axioms G11.TriangleSeven.lift826
#print axioms G11.TriangleSeven.lift8
#print axioms G11.TriangleSeven.seven67
#print axioms G11.lifted67
#print axioms G11.Eighteen.marked_noncolourable
#print axioms G11.Seventeen.exclude60
#print axioms G11.Sixteen.exclude60
#print axioms G11.Seventeen.marked_noncolourable
#print axioms G11.Fifteen.exclude60
#print axioms G11.ceiling52
#print axioms G11.ceiling59
#print axioms G11.wide_weighted
#print axioms safe_fourteen_thirteen_high_two_stage
#print axioms transversal_thirteen_high_two_stage
#print axioms safe_fourteen_thirteen_high_via_two_stage
#print axioms transversal_thirteen_high_via_two_stage
#print axioms safe_fourteen_thirteen_high_wide
#print axioms transversal_thirteen_high_wide
#print axioms safe_fourteen_thirteen_high_via_wide
#print axioms transversal_thirteen_high_via_wide
#print axioms safe_fourteen_of_degree_ten_case
#print axioms G11.raw_rows60
#print axioms G11.raw_rows67
#print axioms G11.two_stage_ceiling59
#print axioms G11.two_stage_exclude67
#print axioms G11.wide_rows60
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
#print axioms G11.q55_weighted_bounds
#print axioms G11.q55_historical_coordinates
#print axioms G11.q55_historical_floor
#print axioms G11.SixAnchor.impossible
#print axioms G11.anchor_twelve_limit
