import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel6

/-! One batch of checked selected-row witnesses. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fifteenTripleWitnesses215_23Shard4 : List ResidualRootTripleWidthWitness := [([4, 0, 0, 0, 2, 3], [4, 0, 5], []),
    ([4, 0, 0, 0, 3, 2], [5, 0, 4], []),
    ([0, 3, 5, 2, 0, 0], [2, 3, 1], []),
    ([0, 4, 3, 2, 0, 0], [3, 1, 2], [])]

theorem fifteenTripleWitnesses215_23Shard4_checked :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[23]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fifteenTripleWitnesses215_23Shard4 = true := by
  decide +kernel

end Erdos151.Order67
