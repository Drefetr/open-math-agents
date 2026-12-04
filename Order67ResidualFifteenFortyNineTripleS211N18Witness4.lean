import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel6

/-! First-row mask buckets for one rooted cut witness. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fifteenFortyNineTripleWitness211_18_4 : ResidualRootTripleWidthWitness := ([4, 4, 3, 3, 3, 0], [0, 1, 2, 3, 4], [(1, 3, 4)])

private theorem checkedBucket0 :
    residualRootTripleWidthBucketCheck 8 6 (atlasLevel6Rows[18]?.getD #[]) residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 fifteenFortyNineTripleWitness211_18_4 [23, 27, 29, 39, 43, 45] = true := by
  decide +kernel

private theorem checkedBucket1 :
    residualRootTripleWidthBucketCheck 8 6 (atlasLevel6Rows[18]?.getD #[]) residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 fifteenFortyNineTripleWitness211_18_4 [54, 58, 60, 77, 86, 101] = true := by
  decide +kernel

private theorem checkedBucket2 :
    residualRootTripleWidthBucketCheck 8 6 (atlasLevel6Rows[18]?.getD #[]) residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 fifteenFortyNineTripleWitness211_18_4 [102, 105, 108, 114, 116, 141] = true := by
  decide +kernel

private theorem checkedBucket3 :
    residualRootTripleWidthBucketCheck 8 6 (atlasLevel6Rows[18]?.getD #[]) residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 fifteenFortyNineTripleWitness211_18_4 [149, 153, 154, 156, 170, 178] = true := by
  decide +kernel

private theorem checkedBucket4 :
    residualRootTripleWidthBucketCheck 8 6 (atlasLevel6Rows[18]?.getD #[]) residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 fifteenFortyNineTripleWitness211_18_4 [184, 197, 201, 204, 210, 212] = true := by
  decide +kernel

private theorem checkedBucket5 :
    residualRootTripleWidthBucketCheck 8 6 (atlasLevel6Rows[18]?.getD #[]) residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 fifteenFortyNineTripleWitness211_18_4 [226, 232, 240] = true := by
  decide +kernel

private abbrev buckets : List (List Nat) := [[23, 27, 29, 39, 43, 45], [54, 58, 60, 77, 86, 101], [102, 105, 108, 114, 116, 141], [149, 153, 154, 156, 170, 178], [184, 197, 201, 204, 210, 212], [226, 232, 240]]

theorem fifteenFortyNineTripleWitness211_18_4_checked :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[18]?.getD #[]) residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 [fifteenFortyNineTripleWitness211_18_4] = true := by
  apply residual_root_triple_width_witness_checked_by_buckets (buckets := buckets)
  · decide
  · decide +kernel
  · apply List.all_eq_true.mp
    simp only [buckets, List.all_cons, List.all_nil, checkedBucket0, checkedBucket1, checkedBucket2, checkedBucket3, checkedBucket4, checkedBucket5, Bool.true_and]

end Erdos151.Order67
