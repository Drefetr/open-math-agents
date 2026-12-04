import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel6

/-! One batch of checked selected-row witnesses. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fifteenFortyNineTripleWitnesses215_32Shard8 : List ResidualRootTripleWidthWitness := [([3, 4, 3, 4, 4, 2], [5, 1, 3, 4, 0, 2], []),
    ([3, 4, 0, 5, 2, 3], [3, 4, 1, 0, 5], []),
    ([3, 4, 0, 5, 3, 2], [3, 5, 1, 0, 4], []),
    ([3, 4, 4, 4, 2, 3], [4, 1, 2, 3, 0, 5], [])]

theorem fifteenFortyNineTripleWitnesses215_32Shard8_checked :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[32]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fifteenFortyNineTripleWitnesses215_32Shard8 = true := by
  decide +kernel

end Erdos151.Order67
