import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel6

/-! One batch of checked selected-row witnesses. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fifteenFortyNineTripleWitnesses215_33Shard8 : List ResidualRootTripleWidthWitness := [([4, 3, 4, 5, 0, 2], [3, 5, 0, 2, 1], []),
    ([4, 3, 5, 3, 3, 3], [2, 0, 1, 3, 4, 5], []),
    ([4, 3, 5, 0, 4, 2], [2, 5, 0, 4, 1], []),
    ([4, 4, 4, 3, 3, 3], [0, 1, 2, 3, 4, 5], [])]

theorem fifteenFortyNineTripleWitnesses215_33Shard8_checked :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[33]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fifteenFortyNineTripleWitnesses215_33Shard8 = true := by
  decide +kernel

end Erdos151.Order67
