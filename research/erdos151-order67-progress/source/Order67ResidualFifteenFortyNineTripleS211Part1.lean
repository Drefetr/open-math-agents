import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel6

/-! Checked selected-row certificates for one group of rooted cuts. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fifteenFortyNineTripleWitnesses211_9 : List ResidualRootTripleWidthWitness := [([5, 3, 3, 3, 3, 4], [0, 5, 1, 2, 3, 4], []),
    ([6, 0, 0, 0, 0, 0], [0], [])]

theorem fifteen_forty_nine_triple_witnesses_checked_211_9 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[9]?.getD #[])
      residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 fifteenFortyNineTripleWitnesses211_9 = true := by
  decide +kernel

abbrev fifteenFortyNineTripleWitnesses211_14 : List ResidualRootTripleWidthWitness := []

theorem fifteen_forty_nine_triple_witnesses_checked_211_14 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[14]?.getD #[])
      residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 fifteenFortyNineTripleWitnesses211_14 = true := by
  decide +kernel

abbrev fifteenFortyNineTripleWitnesses211_15 : List ResidualRootTripleWidthWitness := [([4, 4, 4, 4, 3, 3], [0, 1, 2, 3, 4, 5], [(1, 3, 4)])]

theorem fifteen_forty_nine_triple_witnesses_checked_211_15 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[15]?.getD #[])
      residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 fifteenFortyNineTripleWitnesses211_15 = true := by
  decide +kernel

abbrev fifteenFortyNineTripleWitnesses211_16 : List ResidualRootTripleWidthWitness := [([4, 4, 3, 3, 3, 4], [0, 1, 5, 2, 3, 4], []),
    ([4, 5, 0, 3, 3, 0], [1, 0, 3, 4], [])]

theorem fifteen_forty_nine_triple_witnesses_checked_211_16 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[16]?.getD #[])
      residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 fifteenFortyNineTripleWitnesses211_16 = true := by
  decide +kernel

end Erdos151.Order67
