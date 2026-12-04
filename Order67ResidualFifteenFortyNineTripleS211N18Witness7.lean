import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel6

/-! First-row mask buckets for one rooted cut witness. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fifteenFortyNineTripleWitness211_18_7 : ResidualRootTripleWidthWitness := ([4, 5, 3, 0, 0, 2], [1, 5, 0, 2], [])

private theorem checkedBucket0 :
    residualRootTripleWidthBucketCheck 8 6 (atlasLevel6Rows[18]?.getD #[]) residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 fifteenFortyNineTripleWitness211_18_7 [109, 118, 157, 186, 205, 242] = true := by
  decide +kernel

private abbrev buckets : List (List Nat) := [[109, 118, 157, 186, 205, 242]]

theorem fifteenFortyNineTripleWitness211_18_7_checked :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[18]?.getD #[]) residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 [fifteenFortyNineTripleWitness211_18_7] = true := by
  apply residual_root_triple_width_witness_checked_by_buckets (buckets := buckets)
  · decide
  · decide +kernel
  · apply List.all_eq_true.mp
    simp only [buckets, List.all_cons, List.all_nil, checkedBucket0, Bool.true_and]

end Erdos151.Order67
