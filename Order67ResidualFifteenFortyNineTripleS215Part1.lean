import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel6

/-! Checked selected-row certificates for one group of rooted cuts. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fifteenFortyNineTripleWitnesses215_9 : List ResidualRootTripleWidthWitness := [([5, 3, 3, 3, 3, 5], [0, 5, 1, 2, 3, 4], []),
    ([5, 3, 3, 3, 4, 4], [0, 4, 5, 1, 2, 3], []),
    ([5, 3, 3, 4, 4, 3], [0, 3, 4, 1, 2, 5], []),
    ([7, 0, 0, 0, 0, 0], [0], [])]

theorem fifteen_forty_nine_triple_witnesses_checked_215_9 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[9]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fifteenFortyNineTripleWitnesses215_9 = true := by
  decide +kernel

abbrev fifteenFortyNineTripleWitnesses215_14 : List ResidualRootTripleWidthWitness := [([4, 4, 4, 4, 4, 4], [0, 1, 2, 3, 4, 5], [])]

theorem fifteen_forty_nine_triple_witnesses_checked_215_14 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[14]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fifteenFortyNineTripleWitnesses215_14 = true := by
  decide +kernel

abbrev fifteenFortyNineTripleWitnesses215_15 : List ResidualRootTripleWidthWitness := [([4, 4, 4, 4, 3, 4], [0, 1, 2, 3, 5, 4], []),
    ([4, 4, 4, 5, 3, 3], [3, 0, 1, 2, 4, 5], []),
    ([4, 5, 4, 4, 3, 3], [1, 0, 2, 3, 4, 5], [])]

theorem fifteen_forty_nine_triple_witnesses_checked_215_15 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[15]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fifteenFortyNineTripleWitnesses215_15 = true := by
  decide +kernel

abbrev fifteenFortyNineTripleWitnesses215_16 : List ResidualRootTripleWidthWitness := [([4, 4, 3, 3, 4, 4], [0, 1, 4, 5, 2, 3], [(1, 3, 4)]),
    ([0, 6, 0, 0, 0, 0], [1], []),
    ([5, 5, 0, 3, 3, 0], [0, 1, 3, 4], [])]

theorem fifteen_forty_nine_triple_witnesses_checked_215_16 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[16]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fifteenFortyNineTripleWitnesses215_16 = true := by
  decide +kernel

end Erdos151.Order67
