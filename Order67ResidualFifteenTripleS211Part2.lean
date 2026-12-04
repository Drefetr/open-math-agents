import Order67ResidualFifteenTripleS211N20Witness3
import Order67ResidualFifteenTripleS211N20Witness2
import Order67ResidualFifteenTripleS211N20Witness1
import Order67ResidualFifteenTripleS211N20Witness0
import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel6

/-! Checked selected-row certificates for one group of rooted cuts. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fifteenTripleWitnesses211_20 : List ResidualRootTripleWidthWitness := [([3, 3, 3, 3, 3, 4], [5, 0, 1, 2, 3, 4], [(1, 2, 5)]),
    ([0, 3, 3, 0, 0, 3], [1, 2, 5], [(1, 2, 5)]),
    ([3, 3, 4, 3, 3, 3], [2, 0, 1, 3, 4, 5], [(1, 2, 5)]),
    ([3, 4, 3, 3, 3, 3], [1, 0, 2, 3, 4, 5], [(1, 2, 5)])]

theorem fifteen_triple_witnesses_checked_211_20 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[20]?.getD #[])
      residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 fifteenTripleWitnesses211_20 = true := by
  rw [show fifteenTripleWitnesses211_20 = [fifteenTripleWitness211_20_0] ++ [fifteenTripleWitness211_20_1] ++ [fifteenTripleWitness211_20_2] ++ [fifteenTripleWitness211_20_3] from rfl]
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteenTripleWitness211_20_0_checked, fifteenTripleWitness211_20_1_checked, fifteenTripleWitness211_20_2_checked, fifteenTripleWitness211_20_3_checked, Bool.true_and]

abbrev fifteenTripleWitnesses211_21 : List ResidualRootTripleWidthWitness := [([0, 4, 4, 3, 3, 0], [1, 2, 3, 4], [(1, 2, 3), (2, 3, 4)])]

theorem fifteen_triple_witnesses_checked_211_21 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[21]?.getD #[])
      residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 fifteenTripleWitnesses211_21 = true := by
  decide +kernel

abbrev fifteenTripleWitnesses211_23 : List ResidualRootTripleWidthWitness := [([0, 3, 3, 2, 0, 0], [3, 1, 2], []),
    ([4, 3, 3, 3, 2, 3], [4, 0, 1, 2, 3, 5], []),
    ([4, 3, 3, 3, 3, 2], [5, 0, 1, 2, 3, 4], []),
    ([4, 3, 4, 2, 2, 3], [3, 4, 0, 2, 1, 5], []),
    ([4, 3, 4, 2, 3, 2], [3, 5, 0, 2, 1, 4], []),
    ([4, 4, 3, 2, 2, 3], [3, 4, 0, 1, 2, 5], []),
    ([4, 4, 3, 2, 3, 2], [3, 5, 0, 1, 2, 4], [])]

theorem fifteen_triple_witnesses_checked_211_23 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[23]?.getD #[])
      residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 fifteenTripleWitnesses211_23 = true := by
  decide +kernel

end Erdos151.Order67
