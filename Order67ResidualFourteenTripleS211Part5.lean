import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel5

/-! Checked selected-row certificates for one group of rooted cuts. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fourteenTripleWitnesses211_11 : List ResidualRootTripleWidthWitness := [([3, 0, 2, 3, 0], [2, 0, 3], []),
    ([3, 0, 3, 2, 0], [3, 0, 2], [])]

theorem fourteen_triple_witnesses_checked_211_11 :
    residualRootTripleWidthWitnessCheckWithOptions 8 5 (atlasLevel5Rows[11]?.getD #[])
      residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 fourteenTripleWitnesses211_11 = true := by
  decide +kernel

abbrev fourteenTripleWitnesses211_13 : List ResidualRootTripleWidthWitness := []

theorem fourteen_triple_witnesses_checked_211_13 :
    residualRootTripleWidthWitnessCheckWithOptions 8 5 (atlasLevel5Rows[13]?.getD #[])
      residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 fourteenTripleWitnesses211_13 = true := by
  decide +kernel

end Erdos151.Order67
