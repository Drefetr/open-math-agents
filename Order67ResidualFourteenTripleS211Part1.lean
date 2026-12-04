import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel5

/-! Checked selected-row certificates for one group of rooted cuts. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fourteenTripleWitnesses211_3 : List ResidualRootTripleWidthWitness := [([4, 0, 3, 3, 3], [0, 2, 3, 4], [(0, 2, 3), (0, 2, 4)])]

theorem fourteen_triple_witnesses_checked_211_3 :
    residualRootTripleWidthWitnessCheckWithOptions 8 5 (atlasLevel5Rows[3]?.getD #[])
      residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 fourteenTripleWitnesses211_3 = true := by
  decide +kernel

abbrev fourteenTripleWitnesses211_4 : List ResidualRootTripleWidthWitness := [([4, 0, 3, 2, 0], [3, 0, 2], [(0, 2, 3)]),
    ([4, 3, 0, 0, 2], [4, 0, 1], [(0, 1, 4)]),
    ([5, 3, 0, 0, 2], [0, 4, 1], [])]

theorem fourteen_triple_witnesses_checked_211_4 :
    residualRootTripleWidthWitnessCheckWithOptions 8 5 (atlasLevel5Rows[4]?.getD #[])
      residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 fourteenTripleWitnesses211_4 = true := by
  decide +kernel

abbrev fourteenTripleWitnesses211_5 : List ResidualRootTripleWidthWitness := [([4, 0, 2, 3, 0], [2, 0, 3], [(0, 2, 3)]),
    ([4, 0, 3, 2, 0], [3, 0, 2], [(0, 2, 3)])]

theorem fourteen_triple_witnesses_checked_211_5 :
    residualRootTripleWidthWitnessCheckWithOptions 8 5 (atlasLevel5Rows[5]?.getD #[])
      residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 fourteenTripleWitnesses211_5 = true := by
  decide +kernel

end Erdos151.Order67
