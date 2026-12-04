import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel6

/-! One batch of checked selected-row witnesses. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fifteenFortyNineTripleWitnesses215_33Shard12 : List ResidualRootTripleWidthWitness := [([4, 4, 4, 3, 4, 2], [5, 0, 1, 2, 4, 3], [(0, 2, 3)]),
    ([4, 4, 5, 3, 3, 2], [2, 5, 0, 1, 3, 4], []),
    ([5, 3, 3, 3, 3, 4], [0, 5, 1, 2, 3, 4], []),
    ([5, 3, 3, 3, 4, 3], [0, 4, 1, 2, 3, 5], [(0, 2, 3)])]

theorem fifteenFortyNineTripleWitnesses215_33Shard12_checked :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[33]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fifteenFortyNineTripleWitnesses215_33Shard12 = true := by
  decide +kernel

end Erdos151.Order67
