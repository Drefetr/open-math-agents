import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel6

/-! One batch of checked selected-row witnesses. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fifteenTripleWitnesses215_33Shard8 : List ResidualRootTripleWidthWitness := [([4, 4, 3, 3, 3, 3], [0, 1, 2, 3, 4, 5], []),
    ([4, 4, 3, 3, 4, 2], [5, 0, 1, 4, 2, 3], []),
    ([4, 4, 3, 4, 3, 2], [5, 0, 1, 3, 2, 4], []),
    ([4, 4, 4, 3, 3, 2], [5, 0, 1, 2, 3, 4], [])]

theorem fifteenTripleWitnesses215_33Shard8_checked :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[33]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fifteenTripleWitnesses215_33Shard8 = true := by
  decide +kernel

end Erdos151.Order67
