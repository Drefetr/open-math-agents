import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel6

/-! One batch of checked selected-row witnesses. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fifteenTripleWitnesses215_24Shard8 : List ResidualRootTripleWidthWitness := [([0, 3, 4, 2, 0, 0], [3, 2, 1], []),
    ([0, 4, 2, 3, 0, 0], [2, 1, 3], []),
    ([0, 4, 3, 2, 0, 0], [3, 1, 2], []),
    ([0, 5, 2, 3, 0, 0], [1, 2, 3], [])]

theorem fifteenTripleWitnesses215_24Shard8_checked :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[24]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fifteenTripleWitnesses215_24Shard8 = true := by
  decide +kernel

end Erdos151.Order67
