import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel6

/-! Checked selected-row certificates for one group of rooted cuts. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fifteenFortyNineTripleWitnesses243_33 : List ResidualRootTripleWidthWitness := [([4, 3, 3, 3, 3, 3], [0, 1, 2, 3, 4, 5], []),
    ([4, 3, 3, 3, 4, 2], [0, 4, 5, 1, 2, 3], []),
    ([4, 3, 4, 3, 3, 2], [0, 2, 5, 1, 3, 4], []),
    ([5, 3, 3, 3, 3, 0], [0, 1, 2, 3, 4], [])]

theorem fifteen_forty_nine_triple_witnesses_checked_243_33 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[33]?.getD #[])
      residualRootCommon243 residualRootTouching243 residualRootWidthOptions243 fifteenFortyNineTripleWitnesses243_33 = true := by
  decide +kernel

end Erdos151.Order67
