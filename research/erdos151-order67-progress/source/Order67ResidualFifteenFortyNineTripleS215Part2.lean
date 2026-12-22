import Order67ResidualFifteenFortyNineTripleS215N18Shard12
import Order67ResidualFifteenFortyNineTripleS215N18Shard8
import Order67ResidualFifteenFortyNineTripleS215N18Shard4
import Order67ResidualFifteenFortyNineTripleS215N18Shard0
import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel6

/-! Checked selected-row certificates for one group of rooted cuts. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fifteenFortyNineTripleWitnesses215_18 : List ResidualRootTripleWidthWitness := [([4, 5, 0, 3, 3, 0], [1, 0, 3, 4], []),
    ([5, 4, 0, 3, 3, 0], [0, 1, 3, 4], []),
    ([4, 3, 3, 3, 4, 4], [0, 4, 5, 1, 2, 3], []),
    ([4, 3, 3, 3, 5, 3], [4, 0, 1, 2, 3, 5], []),
    ([4, 3, 3, 4, 4, 3], [0, 3, 4, 1, 2, 5], []),
    ([4, 3, 4, 3, 4, 3], [0, 2, 4, 1, 3, 5], []),
    ([4, 3, 4, 0, 5, 2], [4, 5, 0, 2, 1], []),
    ([4, 3, 4, 4, 4, 2], [5, 0, 2, 3, 4, 1], [(1, 3, 4)]),
    ([4, 3, 5, 3, 4, 0], [2, 0, 4, 1, 3], []),
    ([4, 4, 3, 3, 4, 3], [0, 1, 4, 2, 3, 5], [(1, 3, 4)]),
    ([4, 4, 4, 3, 4, 2], [5, 0, 1, 2, 4, 3], [(1, 3, 4)]),
    ([5, 3, 3, 3, 4, 0], [0, 4, 1, 2, 3], []),
    ([5, 3, 4, 3, 4, 0], [0, 2, 4, 1, 3], [])]

theorem fifteen_forty_nine_triple_witnesses_checked_215_18 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[18]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fifteenFortyNineTripleWitnesses215_18 = true := by
  rw [show fifteenFortyNineTripleWitnesses215_18 = fifteenFortyNineTripleWitnesses215_18Shard0 ++ fifteenFortyNineTripleWitnesses215_18Shard4 ++ fifteenFortyNineTripleWitnesses215_18Shard8 ++ fifteenFortyNineTripleWitnesses215_18Shard12 from rfl]
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteenFortyNineTripleWitnesses215_18Shard0_checked, fifteenFortyNineTripleWitnesses215_18Shard4_checked, fifteenFortyNineTripleWitnesses215_18Shard8_checked, fifteenFortyNineTripleWitnesses215_18Shard12_checked, Bool.true_and]

end Erdos151.Order67
