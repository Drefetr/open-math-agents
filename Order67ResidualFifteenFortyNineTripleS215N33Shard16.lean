import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel6

/-! One batch of checked selected-row witnesses. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fifteenFortyNineTripleWitnesses215_33Shard16 : List ResidualRootTripleWidthWitness := [([5, 3, 4, 3, 3, 3], [0, 2, 1, 3, 4, 5], []),
    ([5, 3, 5, 0, 0, 2], [0, 2, 5, 1], []),
    ([5, 4, 4, 3, 3, 0], [0, 1, 2, 3, 4], [(0, 1, 4), (0, 2, 3)])]

theorem fifteenFortyNineTripleWitnesses215_33Shard16_checked :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[33]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fifteenFortyNineTripleWitnesses215_33Shard16 = true := by
  decide +kernel

end Erdos151.Order67
