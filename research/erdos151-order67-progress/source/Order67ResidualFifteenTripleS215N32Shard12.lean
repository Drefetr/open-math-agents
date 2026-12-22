import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel6

/-! One batch of checked selected-row witnesses. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fifteenTripleWitnesses215_32Shard12 : List ResidualRootTripleWidthWitness := [([3, 3, 5, 0, 3, 2], [2, 5, 0, 1, 4], []),
    ([3, 4, 3, 4, 2, 3], [4, 1, 3, 0, 2, 5], []),
    ([3, 4, 3, 4, 3, 2], [5, 1, 3, 0, 2, 4], []),
    ([3, 4, 4, 3, 2, 3], [4, 1, 2, 0, 3, 5], [])]

theorem fifteenTripleWitnesses215_32Shard12_checked :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[32]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fifteenTripleWitnesses215_32Shard12 = true := by
  decide +kernel

end Erdos151.Order67
