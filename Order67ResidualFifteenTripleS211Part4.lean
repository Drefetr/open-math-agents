import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel6

/-! Checked selected-row certificates for one group of rooted cuts. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fifteenTripleWitnesses211_31 : List ResidualRootTripleWidthWitness := [([0, 3, 0, 3, 2, 0], [4, 1, 3], []),
    ([0, 3, 0, 3, 3, 0], [1, 3, 4], [(1, 3, 4)]),
    ([3, 0, 3, 0, 0, 2], [5, 0, 2], []),
    ([3, 3, 3, 4, 2, 3], [4, 3, 0, 1, 2, 5], []),
    ([0, 3, 0, 5, 2, 0], [3, 4, 1], []),
    ([3, 3, 4, 3, 3, 2], [5, 2, 0, 1, 3, 4], []),
    ([3, 3, 4, 4, 2, 2], [4, 5, 2, 3, 0, 1], []),
    ([3, 0, 5, 0, 0, 2], [2, 5, 0], []),
    ([3, 4, 3, 3, 2, 3], [4, 1, 0, 2, 3, 5], []),
    ([3, 4, 4, 3, 2, 2], [4, 5, 1, 2, 0, 3], []),
    ([4, 3, 3, 3, 3, 2], [5, 0, 1, 2, 3, 4], []),
    ([4, 3, 3, 4, 2, 2], [4, 5, 0, 3, 1, 2], []),
    ([4, 4, 3, 3, 2, 2], [4, 5, 0, 1, 2, 3], []),
    ([5, 0, 3, 0, 0, 2], [0, 5, 2], [])]

theorem fifteen_triple_witnesses_checked_211_31 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[31]?.getD #[])
      residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 fifteenTripleWitnesses211_31 = true := by
  decide +kernel

abbrev fifteenTripleWitnesses211_32 : List ResidualRootTripleWidthWitness := [([3, 3, 3, 3, 0, 0], [0, 1, 2, 3], []),
    ([3, 3, 3, 4, 2, 3], [4, 3, 0, 1, 2, 5], []),
    ([3, 3, 3, 4, 3, 2], [5, 3, 0, 1, 2, 4], []),
    ([3, 3, 4, 3, 2, 3], [4, 2, 0, 1, 3, 5], []),
    ([3, 3, 4, 3, 3, 2], [5, 2, 0, 1, 3, 4], []),
    ([3, 4, 3, 3, 2, 3], [4, 1, 0, 2, 3, 5], []),
    ([3, 4, 3, 3, 3, 2], [5, 1, 0, 2, 3, 4], []),
    ([4, 3, 3, 3, 2, 3], [4, 0, 1, 2, 3, 5], []),
    ([4, 3, 3, 3, 3, 2], [5, 0, 1, 2, 3, 4], [])]

theorem fifteen_triple_witnesses_checked_211_32 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[32]?.getD #[])
      residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 fifteenTripleWitnesses211_32 = true := by
  decide +kernel

end Erdos151.Order67
