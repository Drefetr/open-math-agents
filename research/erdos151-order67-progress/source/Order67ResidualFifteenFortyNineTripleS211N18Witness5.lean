import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel6

/-! First-row mask buckets for one rooted cut witness. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fifteenFortyNineTripleWitness211_18_5 : ResidualRootTripleWidthWitness := ([4, 4, 3, 3, 4, 2], [5, 0, 1, 4, 2, 3], [(0, 3, 4)])

private theorem checkedBucket0 :
    residualRootTripleWidthBucketCheck 8 6 (atlasLevel6Rows[18]?.getD #[]) residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 fifteenFortyNineTripleWitness211_18_5 [3, 5, 6, 9, 10, 12] = true := by
  decide +kernel

private theorem checkedBucket1 :
    residualRootTripleWidthBucketCheck 8 6 (atlasLevel6Rows[18]?.getD #[]) residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 fifteenFortyNineTripleWitness211_18_5 [17, 18, 20, 24, 33, 34] = true := by
  decide +kernel

private theorem checkedBucket2 :
    residualRootTripleWidthBucketCheck 8 6 (atlasLevel6Rows[18]?.getD #[]) residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 fifteenFortyNineTripleWitness211_18_5 [36, 40, 48, 65, 66, 68] = true := by
  decide +kernel

private theorem checkedBucket3 :
    residualRootTripleWidthBucketCheck 8 6 (atlasLevel6Rows[18]?.getD #[]) residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 fifteenFortyNineTripleWitness211_18_5 [72, 80, 96, 129, 130, 132] = true := by
  decide +kernel

private theorem checkedBucket4 :
    residualRootTripleWidthBucketCheck 8 6 (atlasLevel6Rows[18]?.getD #[]) residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 fifteenFortyNineTripleWitness211_18_5 [136, 144, 160, 192] = true := by
  decide +kernel

private abbrev buckets : List (List Nat) := [[3, 5, 6, 9, 10, 12], [17, 18, 20, 24, 33, 34], [36, 40, 48, 65, 66, 68], [72, 80, 96, 129, 130, 132], [136, 144, 160, 192]]

theorem fifteenFortyNineTripleWitness211_18_5_checked :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[18]?.getD #[]) residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 [fifteenFortyNineTripleWitness211_18_5] = true := by
  apply residual_root_triple_width_witness_checked_by_buckets (buckets := buckets)
  · decide
  · decide +kernel
  · apply List.all_eq_true.mp
    simp only [buckets, List.all_cons, List.all_nil, checkedBucket0, checkedBucket1, checkedBucket2, checkedBucket3, checkedBucket4, Bool.true_and]

end Erdos151.Order67
