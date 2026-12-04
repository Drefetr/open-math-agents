import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel6

/-! Checked selected-row certificates for one group of rooted cuts. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fifteenFortyNineTripleWitnesses211_19 : List ResidualRootTripleWidthWitness := [([4, 4, 3, 3, 3, 4], [0, 1, 5, 2, 3, 4], [(0, 1, 5), (0, 3, 4)]),
    ([4, 4, 3, 4, 3, 3], [0, 1, 3, 2, 4, 5], [(0, 3, 4), (1, 2, 5)]),
    ([4, 5, 3, 3, 3, 0], [1, 0, 2, 3, 4], [(0, 3, 4)])]

theorem fifteen_forty_nine_triple_witnesses_checked_211_19 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[19]?.getD #[])
      residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 fifteenFortyNineTripleWitnesses211_19 = true := by
  decide +kernel

end Erdos151.Order67
