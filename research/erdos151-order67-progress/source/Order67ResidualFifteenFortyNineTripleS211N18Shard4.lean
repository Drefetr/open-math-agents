import Order67ResidualFifteenFortyNineTripleS211N18Witness4
import Order67ResidualFifteenFortyNineTripleS211N18Witness5
import Order67ResidualFifteenFortyNineTripleS211N18Witness6
import Order67ResidualFifteenFortyNineTripleS211N18Witness7
import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel6

/-! One batch of checked selected-row witnesses. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fifteenFortyNineTripleWitnesses211_18Shard4 : List ResidualRootTripleWidthWitness := [([4, 4, 3, 3, 3, 0], [0, 1, 2, 3, 4], [(1, 3, 4)]),
    ([4, 4, 3, 3, 4, 2], [5, 0, 1, 4, 2, 3], [(0, 3, 4)]),
    ([4, 4, 4, 3, 3, 0], [0, 1, 2, 3, 4], [(1, 3, 4)]),
    ([4, 5, 3, 0, 0, 2], [1, 5, 0, 2], [])]

theorem fifteenFortyNineTripleWitnesses211_18Shard4_checked :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[18]?.getD #[])
      residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 fifteenFortyNineTripleWitnesses211_18Shard4 = true := by
  rw [show fifteenFortyNineTripleWitnesses211_18Shard4 = [fifteenFortyNineTripleWitness211_18_4] ++ [fifteenFortyNineTripleWitness211_18_5] ++ [fifteenFortyNineTripleWitness211_18_6] ++ [fifteenFortyNineTripleWitness211_18_7] from rfl]
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteenFortyNineTripleWitness211_18_4_checked, fifteenFortyNineTripleWitness211_18_5_checked, fifteenFortyNineTripleWitness211_18_6_checked, fifteenFortyNineTripleWitness211_18_7_checked, Bool.true_and]

end Erdos151.Order67
