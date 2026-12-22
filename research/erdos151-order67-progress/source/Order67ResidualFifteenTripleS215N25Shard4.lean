import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel6

/-! One batch of checked selected-row witnesses. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fifteenTripleWitnesses215_25Shard4 : List ResidualRootTripleWidthWitness := [([0, 3, 2, 4, 0, 0], [2, 3, 1], []),
    ([0, 3, 3, 2, 0, 0], [3, 1, 2], []),
    ([0, 3, 3, 3, 0, 0], [1, 2, 3], []),
    ([0, 3, 4, 2, 0, 0], [3, 2, 1], [])]

theorem fifteenTripleWitnesses215_25Shard4_checked :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[25]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fifteenTripleWitnesses215_25Shard4 = true := by
  decide +kernel

end Erdos151.Order67
