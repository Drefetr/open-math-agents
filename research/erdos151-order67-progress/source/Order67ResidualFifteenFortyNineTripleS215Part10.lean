import Order67ResidualFifteenFortyNineTripleS215N33Shard16
import Order67ResidualFifteenFortyNineTripleS215N33Shard12
import Order67ResidualFifteenFortyNineTripleS215N33Shard8
import Order67ResidualFifteenFortyNineTripleS215N33Shard4
import Order67ResidualFifteenFortyNineTripleS215N33Shard0
import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel6

/-! Checked selected-row certificates for one group of rooted cuts. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fifteenFortyNineTripleWitnesses215_33 : List ResidualRootTripleWidthWitness := [([4, 3, 3, 3, 4, 4], [0, 4, 5, 1, 2, 3], [(0, 2, 3)]),
    ([4, 0, 3, 3, 5, 3], [4, 0, 2, 3, 5], [(0, 2, 3)]),
    ([4, 3, 3, 4, 4, 3], [0, 3, 4, 1, 2, 5], []),
    ([4, 3, 4, 3, 3, 4], [0, 2, 5, 1, 3, 4], []),
    ([4, 3, 4, 3, 4, 3], [0, 2, 4, 1, 3, 5], [(0, 2, 3)]),
    ([0, 3, 4, 0, 5, 2], [4, 5, 2, 1], []),
    ([4, 3, 4, 4, 3, 3], [0, 2, 3, 1, 4, 5], [(0, 2, 3)]),
    ([4, 3, 4, 4, 4, 2], [5, 0, 2, 3, 4, 1], []),
    ([4, 3, 4, 5, 0, 2], [3, 5, 0, 2, 1], []),
    ([4, 3, 5, 3, 3, 3], [2, 0, 1, 3, 4, 5], []),
    ([4, 3, 5, 0, 4, 2], [2, 5, 0, 4, 1], []),
    ([4, 4, 4, 3, 3, 3], [0, 1, 2, 3, 4, 5], []),
    ([4, 4, 4, 3, 4, 2], [5, 0, 1, 2, 4, 3], [(0, 2, 3)]),
    ([4, 4, 5, 3, 3, 2], [2, 5, 0, 1, 3, 4], []),
    ([5, 3, 3, 3, 3, 4], [0, 5, 1, 2, 3, 4], []),
    ([5, 3, 3, 3, 4, 3], [0, 4, 1, 2, 3, 5], [(0, 2, 3)]),
    ([5, 3, 4, 3, 3, 3], [0, 2, 1, 3, 4, 5], []),
    ([5, 3, 5, 0, 0, 2], [0, 2, 5, 1], []),
    ([5, 4, 4, 3, 3, 0], [0, 1, 2, 3, 4], [(0, 1, 4), (0, 2, 3)])]

theorem fifteen_forty_nine_triple_witnesses_checked_215_33 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[33]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fifteenFortyNineTripleWitnesses215_33 = true := by
  rw [show fifteenFortyNineTripleWitnesses215_33 = fifteenFortyNineTripleWitnesses215_33Shard0 ++ fifteenFortyNineTripleWitnesses215_33Shard4 ++ fifteenFortyNineTripleWitnesses215_33Shard8 ++ fifteenFortyNineTripleWitnesses215_33Shard12 ++ fifteenFortyNineTripleWitnesses215_33Shard16 from rfl]
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteenFortyNineTripleWitnesses215_33Shard0_checked, fifteenFortyNineTripleWitnesses215_33Shard4_checked, fifteenFortyNineTripleWitnesses215_33Shard8_checked, fifteenFortyNineTripleWitnesses215_33Shard12_checked, fifteenFortyNineTripleWitnesses215_33Shard16_checked, Bool.true_and]

end Erdos151.Order67
