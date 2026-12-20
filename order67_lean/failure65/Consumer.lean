import order67_lean.failure65.Root
import order67_lean.failure65.Failure65
import order67_lean.failure65.Tests

/-! Independent import and exact consumer types. -/

namespace Erdos151.Order67
open Reduction Exterior41 Failure

example (a : PositionCensus) (b : StarCoverage) (G : Host) :
    ∀ Q, Witness G Q → order Q ≤ 26 → AllCaps Q → Failure65 Q :=
  Failure.failure a b G

example (a : PositionCensus) (b : StarCoverage) (G : Host) (book : Catalogue)
    (p : ∀ Q, Witness G Q → order Q ≤ 26 → PrivateInput G Q)
    (r : ∀ Q, Witness G Q → order Q ≤ 26 → AllCaps Q → Starts Q → Covers book Q)
    (prices : Nonpositive book) : Inputs G book :=
  ⟨p,Failure.failure a b G,r,prices⟩

example : PositionCensus → StarCoverage → ∀ Q : Host, Failure65 Q := Failure.generic

example (a : PositionCensus) (r : RootCoverage) (Q : Host) : Failure65 Q :=
  Failure.generic a (star_of_roots r) Q

-- Floor125.GraphInputs.prescription for any choice of the cap predicate.
example (a : PositionCensus) (b : StarCoverage) (G : Host) (Caps40 : Host → Prop) :
    ∀ Q, Witness G Q → order Q = 27 → edges Q ≤ 124 → Caps40 Q → Failure65 Q :=
  fun Q _ _ _ _ => Failure.generic a b Q

example (a : PositionCensus) (b : StarCoverage) (Q : Host) (_ : order Q = 27)
    (mx : edges Q ≤ 123) (K : Host) (X : Set67) (sub : Sub K Q)
    (four : K4Free K) (ok : Colourable K) (tf : NoTriangle K X)
    (size : count X ≤ 9) (bad : ¬ Blue K X) : edges Q - edges K ≤ 58 :=
  allowance (Failure.generic a b Q) mx sub four ok tf size bad

example (a : PositionCensus) (b : StarCoverage) {G Q : Host}
    (h4 : K4Free G) (w : Witness G Q) (small : order Q ≤ 26) (caps : AllCaps Q) :
    Starts Q := starts a b h4 w small caps

example : (123 : Int) - 65 = 58 ∧ ¬ (124 : Int) - 65 ≤ 58 := by decide
example : (124 : Int) - 65 = 59 := by decide

-- Either of the two archived 33-edge boundary cases is closed before
-- the mask check by the strict 59 allowance on W plus crossing edges.
example : limit 14618999051441344 = 26 ∧ limit 8910291703110856 = 26 := by decide +kernel
example : limit 4477199927680392 = 28 ∧
    reject 4477199927680392 505 (List.finRange 11) 0 = false := by decide +kernel

#print axioms Failure.Critical.codegree
#print axioms Failure.Two.force
#print axioms Failure.Two.two_forced
#print axioms Failure.Critical.light_codegree
#print axioms Failure.Critical.fixed_pair
#print axioms Failure.Critical.endpoint
#print axioms Failure.PairWord.supported
#print axioms Failure.Critical.pair_test
#print axioms Failure.PairTest.nonempty
#print axioms Failure.Critical.pair_survive
#print axioms Failure.Critical.rootTests
#print axioms Failure.star_of_roots
#print axioms Failure.patch
#print axioms Failure.Critical.obstruct
#print axioms Failure.Critical.blocked
#print axioms Failure.Critical.blocked_link
#print axioms Failure.Closed.contacts
#print axioms Failure.Closed.total_contacts
#print axioms Failure.Critical.four_boundary
#print axioms Failure.Critical.twelve_bound
#print axioms Failure.Critical.eleven_bound
#print axioms Failure.Critical.frontier
#print axioms Failure.edge_mono
#print axioms Failure.into_free
#print axioms Failure.split_degree
#print axioms Failure.internal_mass
#print axioms Failure.volumes
#print axioms Failure.degree_sum
#print axioms Failure.partition_edges
#print axioms Failure.inside_size
#print axioms Failure.support_partition
#print axioms Failure.Critical.budget
#print axioms Failure.verified
#print axioms Failure.lamp_iff
#print axioms Failure.charge_bound
#print axioms Failure.charge_base
#print axioms Failure.charge_exact
#print axioms Failure.square_blue
#print axioms Failure.path_blue
#print axioms Failure.groups_edges
#print axioms Failure.groups_mass
#print axioms Failure.decode_jay
#print axioms Failure.decode_triple
#print axioms Failure.explore_sound
#print axioms Failure.eleven
#print axioms Failure.prescription
#print axioms Failure.generic
#print axioms Failure.failure
#print axioms Failure.allowance
#print axioms Failure.starts
#print axioms Failure.delete58
#print axioms Failure.cycle_good
#print axioms Failure.five_blue
#print axioms Failure.label_independent
#print axioms Failure.blue_of_rows
#print axioms Failure.HeadChoice.rows
#print axioms Failure.blue_of_heads
#print axioms Failure.Critical.prescribed_two
#print axioms Failure.Critical.crossing
#print axioms Failure.isolate_codes
#print axioms Failure.Jay.swap
#print axioms Failure.Jay.dis
#print axioms Failure.Jay.first
#print axioms Failure.Jay.second
#print axioms Failure.Jay.forced
#print axioms Failure.jay_blue
#print axioms Failure.mem_edgeList
#print axioms Failure.edgeList_length
#print axioms Failure.two_of_four
#print axioms Failure.two_of_three
#print axioms Failure.index_colouring
#print axioms Failure.four_edges
#print axioms Failure.last
#print axioms Failure.restore_prescribed
#print axioms Failure.leaf_cost
#print axioms Failure.leaf_count
#print axioms Failure.pair_count
#print axioms Failure.restrict_blue
#print axioms Failure.weaken_blue
#print axioms Failure.minimise_fixed
#print axioms Failure.trim_iff
#print axioms Failure.Critical.trim
#print axioms Failure.free_trim
#print axioms Failure.restore_outside
#print axioms Failure.Critical.strong
#print axioms Failure.Critical.eight
#print axioms Failure.Critical.two
#print axioms Failure.Critical.initial
#print axioms Failure.can_move
#print axioms Failure.Critical.move
#print axioms Failure.Small.move_size
#print axioms Failure.reduce_small
#print axioms Failure.reduce_fixed
#print axioms Failure.Orient.enumerate
#print axioms Failure.Orient.simple_four
#print axioms Failure.Orient.accept_sound
#print axioms Failure.orientation_sound
#print axioms Failure.padded_edges
#print axioms Failure.pad_free
#print axioms Failure.common_symm
#print axioms Failure.project_common
#print axioms Failure.project
#print axioms Failure.four_shape
#print axioms Failure.pick_hit
#print axioms Failure.pick_avoid
#print axioms Failure.side_four
#print axioms Failure.side_seven
#print axioms Failure.tripartite_blue
#print axioms Failure.tripartite_bounds
#print axioms Failure.reject_sound
#print axioms Failure.costs
#print axioms Failure.check_sound
#print axioms Failure.eight_table
#print axioms Failure.nine_table
#print axioms Failure.reverse_of_stars
#print axioms Failure.ten_shapes
#print axioms Failure.ten_extension
#print axioms Failure.Tests.empty_iff
#print axioms Failure.Tests.unrestricted_test
#print axioms Failure.Tests.extension_test
#print axioms Failure.Tests.mutation_test
#print axioms Failure.mask_bit
#print axioms Failure.row_bit
#print axioms Failure.pop_count
#print axioms Failure.eleven_total
#print axioms Failure.eleven_count
#print axioms Failure.transport
#print axioms Failure.TripleBase.permute
#print axioms Failure.TripleBase.edges_lower
#print axioms Failure.Triple.separate
#print axioms Failure.triple_cost
#print axioms Failure.triple_base_cost

end Erdos151.Order67
