import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel6

/-! One batch of checked selected-row witnesses. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fifteenFortyNineTripleWitnesses215_31Shard0 : List ResidualRootTripleWidthWitness := [([3, 3, 3, 3, 4, 4], [4, 5, 0, 1, 2, 3], []),
    ([3, 3, 3, 4, 3, 4], [3, 5, 0, 1, 2, 4], []),
    ([3, 3, 4, 4, 3, 3], [2, 3, 0, 1, 4, 5], [(1, 3, 4)]),
    ([3, 4, 3, 4, 2, 4], [4, 1, 3, 5, 0, 2], [])]

theorem fifteenFortyNineTripleWitnesses215_31Shard0_checked :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[31]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fifteenFortyNineTripleWitnesses215_31Shard0 = true := by
  decide +kernel

end Erdos151.Order67
