import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel5

/-! One batch of checked selected-row witnesses. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fourteenTripleWitnesses215_4Shard4 : List ResidualRootTripleWidthWitness := [([4, 4, 3, 0, 2], [4, 0, 1, 2], [(0, 1, 2)]),
    ([4, 4, 4, 2, 0], [3, 0, 1, 2], [(0, 1, 2)]),
    ([5, 3, 0, 0, 2], [0, 4, 1], []),
    ([5, 0, 3, 2, 0], [0, 3, 2], [])]

theorem fourteenTripleWitnesses215_4Shard4_checked :
    residualRootTripleWidthWitnessCheckWithOptions 8 5 (atlasLevel5Rows[4]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fourteenTripleWitnesses215_4Shard4 = true := by
  decide +kernel

end Erdos151.Order67
