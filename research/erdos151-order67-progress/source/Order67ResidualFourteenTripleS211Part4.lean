import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel5

/-! Checked selected-row certificates for one group of rooted cuts. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fourteenTripleWitnesses211_9 : List ResidualRootTripleWidthWitness := [([2, 2, 3, 3, 3], [0, 1, 2, 3, 4], []),
    ([2, 3, 2, 3, 3], [0, 2, 1, 3, 4], []),
    ([3, 2, 3, 2, 3], [1, 3, 0, 2, 4], []),
    ([3, 3, 2, 3, 2], [2, 4, 0, 1, 3], []),
    ([3, 3, 3, 2, 2], [3, 4, 0, 1, 2], [])]

theorem fourteen_triple_witnesses_checked_211_9 :
    residualRootTripleWidthWitnessCheckWithOptions 8 5 (atlasLevel5Rows[9]?.getD #[])
      residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 fourteenTripleWitnesses211_9 = true := by
  decide +kernel

abbrev fourteenTripleWitnesses211_10 : List ResidualRootTripleWidthWitness := [([0, 3, 3, 2, 0], [3, 1, 2], []),
    ([3, 3, 3, 3, 0], [0, 1, 2, 3], []),
    ([0, 3, 4, 2, 0], [3, 2, 1], [(1, 2, 3)]),
    ([0, 4, 3, 2, 0], [3, 1, 2], [(1, 2, 3)]),
    ([0, 3, 3, 3, 0], [1, 2, 3], [(1, 2, 3)])]

theorem fourteen_triple_witnesses_checked_211_10 :
    residualRootTripleWidthWitnessCheckWithOptions 8 5 (atlasLevel5Rows[10]?.getD #[])
      residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 fourteenTripleWitnesses211_10 = true := by
  decide +kernel

end Erdos151.Order67
