import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel6

/-! First-row mask buckets for one rooted cut witness. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fifteenFortyNineTripleWitness215_19_1 : ResidualRootTripleWidthWitness := ([4, 4, 3, 3, 4, 4], [0, 1, 4, 5, 2, 3], [])

private theorem checkedBucket0 :
    residualRootTripleWidthBucketCheck 8 6 (atlasLevel6Rows[19]?.getD #[]) residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fifteenFortyNineTripleWitness215_19_1 [23, 27, 29, 39, 43, 45] = true := by
  decide +kernel

private theorem checkedBucket1 :
    residualRootTripleWidthBucketCheck 8 6 (atlasLevel6Rows[19]?.getD #[]) residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fifteenFortyNineTripleWitness215_19_1 [54, 58, 60, 71, 77, 86] = true := by
  decide +kernel

private theorem checkedBucket2 :
    residualRootTripleWidthBucketCheck 8 6 (atlasLevel6Rows[19]?.getD #[]) residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fifteenFortyNineTripleWitness215_19_1 [99, 101, 102, 105, 108, 114] = true := by
  decide +kernel

private theorem checkedBucket3 :
    residualRootTripleWidthBucketCheck 8 6 (atlasLevel6Rows[19]?.getD #[]) residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fifteenFortyNineTripleWitness215_19_1 [116, 139, 141, 147, 149, 153] = true := by
  decide +kernel

private theorem checkedBucket4 :
    residualRootTripleWidthBucketCheck 8 6 (atlasLevel6Rows[19]?.getD #[]) residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fifteenFortyNineTripleWitness215_19_1 [154, 156, 170, 178, 184, 195] = true := by
  decide +kernel

private theorem checkedBucket5 :
    residualRootTripleWidthBucketCheck 8 6 (atlasLevel6Rows[19]?.getD #[]) residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fifteenFortyNineTripleWitness215_19_1 [197, 201, 204, 210, 212, 226] = true := by
  decide +kernel

private theorem checkedBucket6 :
    residualRootTripleWidthBucketCheck 8 6 (atlasLevel6Rows[19]?.getD #[]) residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fifteenFortyNineTripleWitness215_19_1 [232, 240] = true := by
  decide +kernel

private abbrev buckets : List (List Nat) := [[23, 27, 29, 39, 43, 45], [54, 58, 60, 71, 77, 86], [99, 101, 102, 105, 108, 114], [116, 139, 141, 147, 149, 153], [154, 156, 170, 178, 184, 195], [197, 201, 204, 210, 212, 226], [232, 240]]

theorem fifteenFortyNineTripleWitness215_19_1_checked :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[19]?.getD #[]) residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 [fifteenFortyNineTripleWitness215_19_1] = true := by
  apply residual_root_triple_width_witness_checked_by_buckets (buckets := buckets)
  · decide
  · decide +kernel
  · apply List.all_eq_true.mp
    simp only [buckets, List.all_cons, List.all_nil, checkedBucket0, checkedBucket1, checkedBucket2, checkedBucket3, checkedBucket4, checkedBucket5, checkedBucket6, Bool.true_and]

end Erdos151.Order67
