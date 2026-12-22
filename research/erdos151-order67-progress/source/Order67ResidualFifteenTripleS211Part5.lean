import Order67ResidualFifteenTripleS211N33Witness5
import Order67ResidualFifteenTripleS211N33Witness4
import Order67ResidualFifteenTripleS211N33Witness3
import Order67ResidualFifteenTripleS211N33Witness2
import Order67ResidualFifteenTripleS211N33Witness1
import Order67ResidualFifteenTripleS211N33Witness0
import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel6

/-! Checked selected-row certificates for one group of rooted cuts. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fifteenTripleWitnesses211_33 : List ResidualRootTripleWidthWitness := [([4, 3, 3, 3, 3, 3], [0, 1, 2, 3, 4, 5], [(0, 3, 4)]),
    ([4, 3, 3, 3, 4, 2], [5, 0, 4, 1, 2, 3], [(0, 2, 3)]),
    ([4, 3, 3, 4, 3, 2], [5, 0, 3, 1, 2, 4], [(0, 2, 3)]),
    ([4, 3, 4, 3, 3, 2], [5, 0, 2, 1, 3, 4], [(0, 3, 4)]),
    ([4, 4, 3, 3, 3, 2], [5, 0, 1, 2, 3, 4], [(0, 3, 4)]),
    ([5, 3, 3, 3, 3, 2], [0, 5, 1, 2, 3, 4], [])]

theorem fifteen_triple_witnesses_checked_211_33 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[33]?.getD #[])
      residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 fifteenTripleWitnesses211_33 = true := by
  rw [show fifteenTripleWitnesses211_33 = [fifteenTripleWitness211_33_0] ++ [fifteenTripleWitness211_33_1] ++ [fifteenTripleWitness211_33_2] ++ [fifteenTripleWitness211_33_3] ++ [fifteenTripleWitness211_33_4] ++ [fifteenTripleWitness211_33_5] from rfl]
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteenTripleWitness211_33_0_checked, fifteenTripleWitness211_33_1_checked, fifteenTripleWitness211_33_2_checked, fifteenTripleWitness211_33_3_checked, fifteenTripleWitness211_33_4_checked, fifteenTripleWitness211_33_5_checked, Bool.true_and]

end Erdos151.Order67
