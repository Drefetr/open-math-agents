import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel5

/-! One batch of checked selected-row witnesses. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fourteenTripleWitnesses215_7Shard12 : List ResidualRootTripleWidthWitness := [([4, 4, 3, 3, 0], [0, 1, 2, 3], [])]

theorem fourteenTripleWitnesses215_7Shard12_checked :
    residualRootTripleWidthWitnessCheckWithOptions 8 5 (atlasLevel5Rows[7]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fourteenTripleWitnesses215_7Shard12 = true := by
  decide +kernel

end Erdos151.Order67
