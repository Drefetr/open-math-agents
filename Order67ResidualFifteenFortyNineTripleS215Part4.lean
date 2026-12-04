import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel6

/-! Checked selected-row certificates for one group of rooted cuts. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fifteenFortyNineTripleWitnesses215_20 : List ResidualRootTripleWidthWitness := [([3, 0, 3, 3, 4, 5], [5, 4, 0, 2, 3], []),
    ([3, 3, 3, 4, 4, 4], [3, 4, 5, 0, 1, 2], []),
    ([3, 3, 4, 4, 3, 4], [2, 3, 5, 0, 1, 4], []),
    ([3, 3, 4, 5, 3, 3], [3, 2, 0, 1, 4, 5], [])]

theorem fifteen_forty_nine_triple_witnesses_checked_215_20 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[20]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fifteenFortyNineTripleWitnesses215_20 = true := by
  decide +kernel

end Erdos151.Order67
