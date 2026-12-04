import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel6

/-! One batch of checked selected-row witnesses. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fifteenFortyNineTripleWitnesses211_18Shard0 : List ResidualRootTripleWidthWitness := [([0, 3, 0, 3, 3, 0], [1, 3, 4], [(1, 3, 4)]),
    ([4, 3, 0, 3, 4, 0], [0, 4, 1, 3], [(0, 3, 4), (1, 3, 4)]),
    ([4, 3, 3, 3, 5, 2], [4, 5, 0, 1, 2, 3], [(0, 3, 4)]),
    ([4, 3, 3, 4, 4, 2], [5, 0, 3, 4, 1, 2], [(0, 3, 4)])]

theorem fifteenFortyNineTripleWitnesses211_18Shard0_checked :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[18]?.getD #[])
      residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 fifteenFortyNineTripleWitnesses211_18Shard0 = true := by
  decide +kernel

end Erdos151.Order67
