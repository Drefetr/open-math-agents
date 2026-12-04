import Order67ResidualFifteenFortyNineTripleS211N32Shard4
import Order67ResidualFifteenFortyNineTripleS211N32Shard0
import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel6

/-! Checked selected-row certificates for one group of rooted cuts. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fifteenFortyNineTripleWitnesses211_32 : List ResidualRootTripleWidthWitness := [([0, 3, 3, 3, 0, 0], [1, 2, 3], [(1, 2, 3)]),
    ([3, 3, 3, 4, 2, 4], [4, 3, 5, 0, 1, 2], [(1, 2, 3)]),
    ([3, 3, 3, 4, 3, 3], [3, 0, 1, 2, 4, 5], [(1, 2, 3)]),
    ([3, 3, 3, 5, 2, 3], [3, 4, 0, 1, 2, 5], []),
    ([3, 3, 4, 4, 2, 3], [4, 2, 3, 0, 1, 5], [(1, 2, 3)]),
    ([3, 4, 3, 4, 2, 3], [4, 1, 3, 0, 2, 5], [(1, 2, 3)]),
    ([3, 4, 3, 4, 3, 2], [5, 1, 3, 0, 2, 4], [(0, 2, 3)]),
    ([4, 4, 3, 3, 2, 3], [4, 0, 1, 2, 3, 5], [(1, 2, 3)])]

theorem fifteen_forty_nine_triple_witnesses_checked_211_32 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[32]?.getD #[])
      residualRootCommon211 residualRootTouching211 residualRootWidthOptions211 fifteenFortyNineTripleWitnesses211_32 = true := by
  rw [show fifteenFortyNineTripleWitnesses211_32 = fifteenFortyNineTripleWitnesses211_32Shard0 ++ fifteenFortyNineTripleWitnesses211_32Shard4 from rfl]
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteenFortyNineTripleWitnesses211_32Shard0_checked, fifteenFortyNineTripleWitnesses211_32Shard4_checked, Bool.true_and]

end Erdos151.Order67
