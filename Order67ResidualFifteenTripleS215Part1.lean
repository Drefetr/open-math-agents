import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel6

/-! Checked selected-row certificates for one group of rooted cuts. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fifteenTripleWitnesses215_9 : List ResidualRootTripleWidthWitness := [([5, 3, 3, 3, 3, 4], [0, 5, 1, 2, 3, 4], []),
    ([5, 3, 3, 3, 4, 3], [0, 4, 1, 2, 3, 5], []),
    ([5, 3, 3, 4, 3, 3], [0, 3, 1, 2, 4, 5], []),
    ([5, 3, 4, 3, 3, 3], [0, 2, 1, 3, 4, 5], []),
    ([5, 4, 3, 3, 3, 3], [0, 1, 2, 3, 4, 5], []),
    ([6, 0, 0, 0, 0, 0], [0], [])]

theorem fifteen_triple_witnesses_checked_215_9 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[9]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fifteenTripleWitnesses215_9 = true := by
  decide +kernel

abbrev fifteenTripleWitnesses215_14 : List ResidualRootTripleWidthWitness := []

theorem fifteen_triple_witnesses_checked_215_14 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[14]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fifteenTripleWitnesses215_14 = true := by
  decide +kernel

abbrev fifteenTripleWitnesses215_15 : List ResidualRootTripleWidthWitness := [([4, 4, 4, 4, 3, 3], [0, 1, 2, 3, 4, 5], [])]

theorem fifteen_triple_witnesses_checked_215_15 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[15]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fifteenTripleWitnesses215_15 = true := by
  decide +kernel

abbrev fifteenTripleWitnesses215_16 : List ResidualRootTripleWidthWitness := [([4, 4, 0, 3, 3, 0], [0, 1, 3, 4], []),
    ([4, 4, 3, 0, 0, 3], [0, 1, 2, 5], []),
    ([4, 5, 0, 3, 3, 0], [1, 0, 3, 4], []),
    ([5, 4, 0, 3, 3, 0], [0, 1, 3, 4], [])]

theorem fifteen_triple_witnesses_checked_215_16 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[16]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fifteenTripleWitnesses215_16 = true := by
  decide +kernel

abbrev fifteenTripleWitnesses215_18 : List ResidualRootTripleWidthWitness := [([0, 3, 0, 3, 3, 0], [1, 3, 4], []),
    ([4, 3, 3, 3, 4, 3], [0, 4, 1, 2, 3, 5], []),
    ([4, 0, 3, 0, 0, 2], [5, 0, 2], []),
    ([4, 3, 3, 4, 3, 3], [0, 3, 1, 2, 4, 5], []),
    ([4, 3, 4, 3, 4, 2], [5, 0, 2, 4, 1, 3], []),
    ([4, 3, 4, 4, 3, 2], [5, 0, 2, 3, 1, 4], []),
    ([4, 4, 0, 3, 3, 0], [0, 1, 3, 4], []),
    ([5, 0, 3, 0, 0, 2], [0, 5, 2], []),
    ([6, 0, 0, 0, 0, 0], [0], [])]

theorem fifteen_triple_witnesses_checked_215_18 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[18]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fifteenTripleWitnesses215_18 = true := by
  decide +kernel

end Erdos151.Order67
