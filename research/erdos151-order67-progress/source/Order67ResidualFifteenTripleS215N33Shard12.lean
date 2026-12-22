import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel6

/-! One batch of checked selected-row witnesses. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fifteenTripleWitnesses215_33Shard12 : List ResidualRootTripleWidthWitness := [([4, 5, 3, 3, 0, 2], [1, 5, 0, 2, 3], []),
    ([5, 3, 3, 3, 3, 3], [0, 1, 2, 3, 4, 5], []),
    ([5, 3, 3, 0, 0, 2], [0, 5, 1, 2], []),
    ([5, 3, 4, 0, 0, 2], [0, 5, 2, 1], [])]

theorem fifteenTripleWitnesses215_33Shard12_checked :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[33]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fifteenTripleWitnesses215_33Shard12 = true := by
  decide +kernel

end Erdos151.Order67
