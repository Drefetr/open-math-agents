import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel6

/-! First-row mask buckets for one rooted cut witness. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fifteenFortyNineTripleWitness215_19_0 : ResidualRootTripleWidthWitness := ([4, 4, 3, 3, 3, 5], [5, 0, 1, 2, 3, 4], [])

private theorem checkedBucket0 :
    residualRootTripleWidthBucketCheck 8 6 (atlasLevel6Rows[19]?.getD #[]) residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fifteenFortyNineTripleWitness215_19_0 [103, 109, 118, 155, 157, 186] = true := by
  decide +kernel

private theorem checkedBucket1 :
    residualRootTripleWidthBucketCheck 8 6 (atlasLevel6Rows[19]?.getD #[]) residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fifteenFortyNineTripleWitness215_19_0 [205, 242] = true := by
  decide +kernel

private abbrev buckets : List (List Nat) := [[103, 109, 118, 155, 157, 186], [205, 242]]

theorem fifteenFortyNineTripleWitness215_19_0_checked :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[19]?.getD #[]) residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 [fifteenFortyNineTripleWitness215_19_0] = true := by
  apply residual_root_triple_width_witness_checked_by_buckets (buckets := buckets)
  · decide
  · decide +kernel
  · apply List.all_eq_true.mp
    simp only [buckets, List.all_cons, List.all_nil, checkedBucket0, checkedBucket1, Bool.true_and]

end Erdos151.Order67
