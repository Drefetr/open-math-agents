import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel5

/-! One batch of checked selected-row witnesses. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fourteenTripleWitnesses215_9Shard24 : List ResidualRootTripleWidthWitness := [([4, 3, 3, 2, 2], [3, 4, 0, 1, 2], [])]

theorem fourteenTripleWitnesses215_9Shard24_checked :
    residualRootTripleWidthWitnessCheckWithOptions 8 5 (atlasLevel5Rows[9]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fourteenTripleWitnesses215_9Shard24 = true := by
  decide +kernel

end Erdos151.Order67
