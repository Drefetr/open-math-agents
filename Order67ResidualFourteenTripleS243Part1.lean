import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel5

/-! Checked selected-row certificates for one group of rooted cuts. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fourteenTripleWitnesses243_3 : List ResidualRootTripleWidthWitness := []

theorem fourteen_triple_witnesses_checked_243_3 :
    residualRootTripleWidthWitnessCheckWithOptions 8 5 (atlasLevel5Rows[3]?.getD #[])
      residualRootCommon243 residualRootTouching243 residualRootWidthOptions243 fourteenTripleWitnesses243_3 = true := by
  decide +kernel

abbrev fourteenTripleWitnesses243_4 : List ResidualRootTripleWidthWitness := [([4, 3, 0, 0, 2], [0, 4, 1], [])]

theorem fourteen_triple_witnesses_checked_243_4 :
    residualRootTripleWidthWitnessCheckWithOptions 8 5 (atlasLevel5Rows[4]?.getD #[])
      residualRootCommon243 residualRootTouching243 residualRootWidthOptions243 fourteenTripleWitnesses243_4 = true := by
  decide +kernel

abbrev fourteenTripleWitnesses243_5 : List ResidualRootTripleWidthWitness := []

theorem fourteen_triple_witnesses_checked_243_5 :
    residualRootTripleWidthWitnessCheckWithOptions 8 5 (atlasLevel5Rows[5]?.getD #[])
      residualRootCommon243 residualRootTouching243 residualRootWidthOptions243 fourteenTripleWitnesses243_5 = true := by
  decide +kernel

abbrev fourteenTripleWitnesses243_7 : List ResidualRootTripleWidthWitness := [([3, 3, 3, 3, 0], [0, 1, 2, 3], [])]

theorem fourteen_triple_witnesses_checked_243_7 :
    residualRootTripleWidthWitnessCheckWithOptions 8 5 (atlasLevel5Rows[7]?.getD #[])
      residualRootCommon243 residualRootTouching243 residualRootWidthOptions243 fourteenTripleWitnesses243_7 = true := by
  decide +kernel

abbrev fourteenTripleWitnesses243_8 : List ResidualRootTripleWidthWitness := [([3, 3, 0, 0, 2], [4, 0, 1], [])]

theorem fourteen_triple_witnesses_checked_243_8 :
    residualRootTripleWidthWitnessCheckWithOptions 8 5 (atlasLevel5Rows[8]?.getD #[])
      residualRootCommon243 residualRootTouching243 residualRootWidthOptions243 fourteenTripleWitnesses243_8 = true := by
  decide +kernel

abbrev fourteenTripleWitnesses243_9 : List ResidualRootTripleWidthWitness := []

theorem fourteen_triple_witnesses_checked_243_9 :
    residualRootTripleWidthWitnessCheckWithOptions 8 5 (atlasLevel5Rows[9]?.getD #[])
      residualRootCommon243 residualRootTouching243 residualRootWidthOptions243 fourteenTripleWitnesses243_9 = true := by
  decide +kernel

abbrev fourteenTripleWitnesses243_10 : List ResidualRootTripleWidthWitness := [([0, 3, 3, 2, 0], [3, 1, 2], [])]

theorem fourteen_triple_witnesses_checked_243_10 :
    residualRootTripleWidthWitnessCheckWithOptions 8 5 (atlasLevel5Rows[10]?.getD #[])
      residualRootCommon243 residualRootTouching243 residualRootWidthOptions243 fourteenTripleWitnesses243_10 = true := by
  decide +kernel

abbrev fourteenTripleWitnesses243_11 : List ResidualRootTripleWidthWitness := []

theorem fourteen_triple_witnesses_checked_243_11 :
    residualRootTripleWidthWitnessCheckWithOptions 8 5 (atlasLevel5Rows[11]?.getD #[])
      residualRootCommon243 residualRootTouching243 residualRootWidthOptions243 fourteenTripleWitnesses243_11 = true := by
  decide +kernel

abbrev fourteenTripleWitnesses243_13 : List ResidualRootTripleWidthWitness := []

theorem fourteen_triple_witnesses_checked_243_13 :
    residualRootTripleWidthWitnessCheckWithOptions 8 5 (atlasLevel5Rows[13]?.getD #[])
      residualRootCommon243 residualRootTouching243 residualRootWidthOptions243 fourteenTripleWitnesses243_13 = true := by
  decide +kernel

end Erdos151.Order67
