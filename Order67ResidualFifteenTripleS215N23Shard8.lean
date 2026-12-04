import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel6

/-! One batch of checked selected-row witnesses. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fifteenTripleWitnesses215_23Shard8 : List ResidualRootTripleWidthWitness := [([0, 5, 3, 2, 0, 0], [1, 3, 2], []),
    ([6, 0, 0, 0, 0, 0], [0], [])]

theorem fifteenTripleWitnesses215_23Shard8_checked :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[23]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fifteenTripleWitnesses215_23Shard8 = true := by
  decide +kernel

end Erdos151.Order67
