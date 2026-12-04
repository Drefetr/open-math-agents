import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel6

/-! Checked selected-row certificates for one group of rooted cuts. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fifteenTripleWitnesses211_9 : List ResidualRootTripleWidthWitness := [([5, 3, 3, 3, 3, 3], [0, 1, 2, 3, 4, 5], [])]

theorem fifteen_triple_witnesses_checked_211_9 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[9]?.getD #[])
      residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 fifteenTripleWitnesses211_9 = true := by
  decide +kernel

abbrev fifteenTripleWitnesses211_14 : List ResidualRootTripleWidthWitness := []

theorem fifteen_triple_witnesses_checked_211_14 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[14]?.getD #[])
      residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 fifteenTripleWitnesses211_14 = true := by
  decide +kernel

abbrev fifteenTripleWitnesses211_15 : List ResidualRootTripleWidthWitness := []

theorem fifteen_triple_witnesses_checked_211_15 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[15]?.getD #[])
      residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 fifteenTripleWitnesses211_15 = true := by
  decide +kernel

abbrev fifteenTripleWitnesses211_16 : List ResidualRootTripleWidthWitness := [([4, 4, 3, 3, 3, 3], [0, 1, 2, 3, 4, 5], [])]

theorem fifteen_triple_witnesses_checked_211_16 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[16]?.getD #[])
      residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 fifteenTripleWitnesses211_16 = true := by
  decide +kernel

abbrev fifteenTripleWitnesses211_18 : List ResidualRootTripleWidthWitness := [([4, 3, 3, 3, 3, 3], [0, 1, 2, 3, 4, 5], []),
    ([4, 3, 3, 3, 4, 2], [5, 0, 4, 1, 2, 3], [(1, 3, 4)]),
    ([4, 3, 3, 4, 3, 2], [5, 0, 3, 1, 2, 4], [(1, 3, 4)]),
    ([4, 3, 4, 3, 3, 2], [5, 0, 2, 1, 3, 4], []),
    ([4, 4, 3, 3, 3, 2], [5, 0, 1, 2, 3, 4], []),
    ([5, 0, 3, 0, 0, 2], [0, 5, 2], [])]

theorem fifteen_triple_witnesses_checked_211_18 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[18]?.getD #[])
      residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 fifteenTripleWitnesses211_18 = true := by
  decide +kernel

abbrev fifteenTripleWitnesses211_19 : List ResidualRootTripleWidthWitness := [([4, 4, 3, 3, 3, 3], [0, 1, 2, 3, 4, 5], [(0, 3, 4), (1, 2, 5)])]

theorem fifteen_triple_witnesses_checked_211_19 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[19]?.getD #[])
      residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 fifteenTripleWitnesses211_19 = true := by
  decide +kernel

end Erdos151.Order67
