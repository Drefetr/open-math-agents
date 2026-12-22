import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel6

/-! First-row mask buckets for one rooted cut witness. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fifteenTripleWitness211_33_5 : ResidualRootTripleWidthWitness := ([5, 3, 3, 3, 3, 2], [0, 5, 1, 2, 3, 4], [])

private theorem checkedBucket0 :
    residualRootTripleWidthBucketCheck 8 6 (atlasLevel6Rows[33]?.getD #[]) residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 fifteenTripleWitness211_33_5 [109, 118, 157, 186, 205, 242] = true := by
  decide +kernel

private abbrev buckets : List (List Nat) := [[109, 118, 157, 186, 205, 242]]

theorem fifteenTripleWitness211_33_5_checked :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[33]?.getD #[]) residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 [fifteenTripleWitness211_33_5] = true := by
  apply residual_root_triple_width_witness_checked_by_buckets (buckets := buckets)
  · decide
  · decide +kernel
  · apply List.all_eq_true.mp
    simp only [buckets, List.all_cons, List.all_nil, checkedBucket0, Bool.true_and]

end Erdos151.Order67
