import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel6

/-! Checked selected-row certificates for one group of rooted cuts. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fifteenFortyNineTripleWitnesses211_24 : List ResidualRootTripleWidthWitness := [([0, 3, 3, 3, 0, 0], [1, 2, 3], [(1, 2, 3)]),
    ([3, 3, 2, 4, 2, 4], [2, 4, 3, 5, 0, 1], []),
    ([3, 4, 2, 3, 2, 4], [2, 4, 1, 5, 0, 3], []),
    ([4, 4, 2, 3, 2, 3], [2, 4, 0, 1, 3, 5], [])]

theorem fifteen_forty_nine_triple_witnesses_checked_211_24 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[24]?.getD #[])
      residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 fifteenFortyNineTripleWitnesses211_24 = true := by
  decide +kernel

abbrev fifteenFortyNineTripleWitnesses211_25 : List ResidualRootTripleWidthWitness := []

theorem fifteen_forty_nine_triple_witnesses_checked_211_25 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[25]?.getD #[])
      residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 fifteenFortyNineTripleWitnesses211_25 = true := by
  decide +kernel

abbrev fifteenFortyNineTripleWitnesses211_28 : List ResidualRootTripleWidthWitness := [([4, 4, 0, 3, 3, 0], [0, 1, 3, 4], [(0, 1, 3), (1, 3, 4)]),
    ([4, 4, 0, 4, 2, 0], [4, 0, 1, 3], [(0, 1, 3), (1, 3, 4)])]

theorem fifteen_forty_nine_triple_witnesses_checked_211_28 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[28]?.getD #[])
      residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 fifteenFortyNineTripleWitnesses211_28 = true := by
  decide +kernel

end Erdos151.Order67
