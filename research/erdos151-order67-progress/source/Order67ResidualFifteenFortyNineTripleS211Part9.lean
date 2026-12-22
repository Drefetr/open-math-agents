import Order67ResidualFifteenFortyNineTripleS211N33Shard8
import Order67ResidualFifteenFortyNineTripleS211N33Shard4
import Order67ResidualFifteenFortyNineTripleS211N33Shard0
import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel6

/-! Checked selected-row certificates for one group of rooted cuts. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fifteenFortyNineTripleWitnesses211_33 : List ResidualRootTripleWidthWitness := [([4, 0, 3, 3, 3, 0], [0, 2, 3, 4], [(0, 2, 3), (0, 3, 4)]),
    ([4, 0, 3, 3, 4, 0], [0, 4, 2, 3], [(0, 2, 3), (0, 3, 4)]),
    ([4, 0, 3, 3, 5, 2], [4, 5, 0, 2, 3], [(0, 2, 3)]),
    ([4, 3, 3, 4, 4, 2], [5, 0, 3, 4, 1, 2], [(0, 1, 4), (0, 2, 3)]),
    ([4, 0, 4, 3, 3, 0], [0, 2, 3, 4], [(0, 2, 3), (0, 3, 4)]),
    ([4, 3, 4, 3, 4, 2], [5, 0, 2, 4, 1, 3], [(0, 2, 3), (0, 3, 4)]),
    ([5, 3, 3, 3, 3, 3], [0, 1, 2, 3, 4, 5], []),
    ([5, 3, 3, 3, 4, 2], [0, 5, 4, 1, 2, 3], [(0, 1, 4), (0, 2, 3)]),
    ([5, 3, 4, 3, 3, 2], [0, 5, 2, 1, 3, 4], [(0, 2, 3)]),
    ([6, 0, 0, 0, 0, 0], [0], [])]

theorem fifteen_forty_nine_triple_witnesses_checked_211_33 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[33]?.getD #[])
      residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 fifteenFortyNineTripleWitnesses211_33 = true := by
  rw [show fifteenFortyNineTripleWitnesses211_33 = fifteenFortyNineTripleWitnesses211_33Shard0 ++ fifteenFortyNineTripleWitnesses211_33Shard4 ++ fifteenFortyNineTripleWitnesses211_33Shard8 from rfl]
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteenFortyNineTripleWitnesses211_33Shard0_checked, fifteenFortyNineTripleWitnesses211_33Shard4_checked, fifteenFortyNineTripleWitnesses211_33Shard8_checked, Bool.true_and]

end Erdos151.Order67
