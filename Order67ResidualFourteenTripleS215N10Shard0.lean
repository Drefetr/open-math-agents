import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel5

/-! One batch of checked selected-row witnesses. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fourteenTripleWitnesses215_10Shard0 : List ResidualRootTripleWidthWitness := [([0, 3, 3, 2, 0], [3, 1, 2], []),
    ([3, 3, 3, 0, 0], [0, 1, 2], []),
    ([0, 3, 4, 2, 0], [3, 2, 1], []),
    ([3, 3, 4, 3, 2], [4, 2, 0, 1, 3], [(0, 1, 2)])]

theorem fourteenTripleWitnesses215_10Shard0_checked :
    residualRootTripleWidthWitnessCheckWithOptions 8 5 (atlasLevel5Rows[10]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fourteenTripleWitnesses215_10Shard0 = true := by
  decide +kernel

end Erdos151.Order67
