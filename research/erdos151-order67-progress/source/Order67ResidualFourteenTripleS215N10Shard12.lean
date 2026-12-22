import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel5

/-! One batch of checked selected-row witnesses. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fourteenTripleWitnesses215_10Shard12 : List ResidualRootTripleWidthWitness := [([4, 4, 3, 3, 1], [4, 0, 1, 2, 3], [(0, 1, 2)]),
    ([4, 4, 4, 2, 0], [3, 0, 1, 2], [(0, 1, 2)]),
    ([6, 0, 0, 0, 0], [0], [])]

theorem fourteenTripleWitnesses215_10Shard12_checked :
    residualRootTripleWidthWitnessCheckWithOptions 8 5 (atlasLevel5Rows[10]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fourteenTripleWitnesses215_10Shard12 = true := by
  decide +kernel

end Erdos151.Order67
