import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel5

/-! Checked selected-row certificates for one group of rooted cuts. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fourteenTripleWitnesses211_8 : List ResidualRootTripleWidthWitness := [([3, 3, 0, 0, 2], [4, 0, 1], []),
    ([3, 3, 0, 0, 3], [0, 1, 4], [(0, 1, 4)]),
    ([3, 4, 0, 0, 2], [4, 1, 0], [(0, 1, 4)]),
    ([3, 4, 3, 2, 2], [3, 4, 1, 0, 2], []),
    ([4, 3, 2, 3, 2], [2, 4, 0, 1, 3], []),
    ([4, 3, 0, 0, 2], [4, 0, 1], [(0, 1, 4)])]

theorem fourteen_triple_witnesses_checked_211_8 :
    residualRootTripleWidthWitnessCheckWithOptions 8 5 (atlasLevel5Rows[8]?.getD #[])
      residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 fourteenTripleWitnesses211_8 = true := by
  decide +kernel

end Erdos151.Order67
