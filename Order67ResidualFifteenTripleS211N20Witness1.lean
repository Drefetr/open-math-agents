import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel6

/-! First-row mask buckets for one rooted cut witness. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fifteenTripleWitness211_20_1 : ResidualRootTripleWidthWitness := ([0, 3, 3, 0, 0, 3], [1, 2, 5], [(1, 2, 5)])

private theorem checkedBucket0 :
    residualRootTripleWidthBucketCheck 8 6 (atlasLevel6Rows[20]?.getD #[]) residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 fifteenTripleWitness211_20_1 [7, 11, 13, 19, 21, 22] = true := by
  decide +kernel

private theorem checkedBucket1 :
    residualRootTripleWidthBucketCheck 8 6 (atlasLevel6Rows[20]?.getD #[]) residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 fifteenTripleWitness211_20_1 [25, 26, 28, 35, 37, 38] = true := by
  decide +kernel

private theorem checkedBucket2 :
    residualRootTripleWidthBucketCheck 8 6 (atlasLevel6Rows[20]?.getD #[]) residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 fifteenTripleWitness211_20_1 [41, 42, 44, 50, 52, 56] = true := by
  decide +kernel

private theorem checkedBucket3 :
    residualRootTripleWidthBucketCheck 8 6 (atlasLevel6Rows[20]?.getD #[]) residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 fifteenTripleWitness211_20_1 [69, 70, 73, 76, 82, 84] = true := by
  decide +kernel

private theorem checkedBucket4 :
    residualRootTripleWidthBucketCheck 8 6 (atlasLevel6Rows[20]?.getD #[]) residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 fifteenTripleWitness211_20_1 [97, 98, 100, 104, 112, 133] = true := by
  decide +kernel

private theorem checkedBucket5 :
    residualRootTripleWidthBucketCheck 8 6 (atlasLevel6Rows[20]?.getD #[]) residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 fifteenTripleWitness211_20_1 [137, 138, 140, 145, 146, 148] = true := by
  decide +kernel

private theorem checkedBucket6 :
    residualRootTripleWidthBucketCheck 8 6 (atlasLevel6Rows[20]?.getD #[]) residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 fifteenTripleWitness211_20_1 [152, 162, 168, 176, 193, 194] = true := by
  decide +kernel

private theorem checkedBucket7 :
    residualRootTripleWidthBucketCheck 8 6 (atlasLevel6Rows[20]?.getD #[]) residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 fifteenTripleWitness211_20_1 [196, 200, 208, 224] = true := by
  decide +kernel

private abbrev buckets : List (List Nat) := [[7, 11, 13, 19, 21, 22], [25, 26, 28, 35, 37, 38], [41, 42, 44, 50, 52, 56], [69, 70, 73, 76, 82, 84], [97, 98, 100, 104, 112, 133], [137, 138, 140, 145, 146, 148], [152, 162, 168, 176, 193, 194], [196, 200, 208, 224]]

theorem fifteenTripleWitness211_20_1_checked :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[20]?.getD #[]) residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 [fifteenTripleWitness211_20_1] = true := by
  apply residual_root_triple_width_witness_checked_by_buckets (buckets := buckets)
  · decide
  · decide +kernel
  · apply List.all_eq_true.mp
    simp only [buckets, List.all_cons, List.all_nil, checkedBucket0, checkedBucket1, checkedBucket2, checkedBucket3, checkedBucket4, checkedBucket5, checkedBucket6, checkedBucket7, Bool.true_and]

end Erdos151.Order67
