import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel6

/-! One batch of checked selected-row witnesses. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fifteenTripleWitnesses215_25Shard8 : List ResidualRootTripleWidthWitness := [([0, 4, 2, 3, 0, 0], [2, 1, 3], []),
    ([0, 4, 3, 2, 0, 0], [3, 1, 2], []),
    ([3, 0, 0, 0, 2, 4], [4, 5, 0], []),
    ([3, 0, 0, 0, 4, 2], [5, 4, 0], [])]

theorem fifteenTripleWitnesses215_25Shard8_checked :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[25]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fifteenTripleWitnesses215_25Shard8 = true := by
  decide +kernel

end Erdos151.Order67
