import Realise75
import AuditContracts76
import Assembly76

#check Price58.R6.imageLink_iff
#print axioms Price58.R6.imageLink_iff
#check Price58.R6.mapSubgraph
#print axioms Price58.R6.mapSubgraph
#check Price58.R6.mapSenders
#print axioms Price58.R6.mapSenders
#check Price58.R6.extendSigning
#print axioms Price58.R6.extendSigning
#check Price58.R6.extendSigning_apply
#print axioms Price58.R6.extendSigning_apply
#check Price58.R6.imageRim
#print axioms Price58.R6.imageRim
#check Price58.R6.mapSignals
#print axioms Price58.R6.mapSignals
#check Price58.R6.mapSelector
#print axioms Price58.R6.mapSelector
#check Price58.R6.mapTriangleLeaf
#print axioms Price58.R6.mapTriangleLeaf
#check Price58.R6.bare_iff
#print axioms Price58.R6.bare_iff
#check Price58.R6.mapSafe_iff
#print axioms Price58.R6.mapSafe_iff
#check Price58.R6.mapSafeCap
#print axioms Price58.R6.mapSafeCap
#check Price58.R6.rooted
#print axioms Price58.R6.rooted
#check Price58.R6.rooted_image
#print axioms Price58.R6.rooted_image
#check Price58.R6.rooted_only
#print axioms Price58.R6.rooted_only
#check Price58.R6.mapRoots
#print axioms Price58.R6.mapRoots
#check Price58.R6.mapFour
#print axioms Price58.R6.mapFour

#check Price58.R6.Contracts.OuterFrame.induced
#print axioms Price58.R6.Contracts.OuterFrame.induced
#check Price58.R6.Contracts.OuterFrame.host
#print axioms Price58.R6.Contracts.OuterFrame.host
#check Price58.R6.Contracts.OuterFrame.realised
#print axioms Price58.R6.Contracts.OuterFrame.realised
#check Price58.R6.Contracts.OuterFrame.target
#print axioms Price58.R6.Contracts.OuterFrame.target
#check Price58.R6.from_constructors
#print axioms Price58.R6.from_constructors
#check Price58.R6.amplification76
#print axioms Price58.R6.amplification76
#check Price58.R6.leavesAdapter
#print axioms Price58.R6.leavesAdapter
#check Price58.R6.leaves76
#print axioms Price58.R6.leaves76
#check Price58.R6.three_constructors
#print axioms Price58.R6.three_constructors
#check Price58.R6.spanning_layer
#print axioms Price58.R6.spanning_layer
#check Price58.R6.actual_frames
#print axioms Price58.R6.actual_frames
#check Price58.R6.realise_design
#print axioms Price58.R6.realise_design
#check Price58.R6.cube_three_roots
#print axioms Price58.R6.cube_three_roots
#check Price58.R6.unbounded_three_roots
#print axioms Price58.R6.unbounded_three_roots
#check Price58.R6.Negative.makeNegative
#print axioms Price58.R6.Negative.makeNegative
#check Price58.R6.makeCore72
#print axioms Price58.R6.makeCore72
#check Price58.R6.hasLeafKit
#print axioms Price58.R6.hasLeafKit
#check Price58.Walk.Host.target
#print axioms Price58.Walk.Host.target
#check Price58.Walk.unbounded_host
#print axioms Price58.Walk.unbounded_host

#check Price58.R6.makeLayer
#print axioms Price58.R6.makeLayer
#check Price58.R6.Outer75.Plan.frame
#print axioms Price58.R6.Outer75.Plan.frame
#check Price58.R6.realise75
#print axioms Price58.R6.realise75
#check Price58.R6.unbounded_price75
#print axioms Price58.R6.unbounded_price75

#check Price58.R6.chosen_constructors
#print axioms Price58.R6.chosen_constructors
#check Price58.R6.chosen75
#print axioms Price58.R6.chosen75

/-- Independent route through the supplied selector of 73, without
requiring a frame for arbitrary enlarged local types. -/
theorem Price58.R6.via_chosen75 :
    ∀ h : ℕ, 0 < h → ∃ r, h < r ∧ ∃ m₀, ∀ m ≥ m₀, Price58.Walk.Achieved h r m :=
  Price58.R6.chosen_constructors Price58.R6.chosen75

#check Price58.R6.via_chosen75
#print axioms Price58.R6.via_chosen75
