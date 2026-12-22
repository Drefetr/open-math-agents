import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel6

/-! One batch of checked selected-row witnesses. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fifteenFortyNineTripleWitnesses211_33Shard8 : List ResidualRootTripleWidthWitness := [([5, 3, 4, 3, 3, 2], [0, 5, 2, 1, 3, 4], [(0, 2, 3)]),
    ([6, 0, 0, 0, 0, 0], [0], [])]

theorem fifteenFortyNineTripleWitnesses211_33Shard8_checked :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[33]?.getD #[])
      residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 fifteenFortyNineTripleWitnesses211_33Shard8 = true := by
  decide +kernel

end Erdos151.Order67
