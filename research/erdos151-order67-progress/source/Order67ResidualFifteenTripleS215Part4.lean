import Order67ResidualFifteenTripleS215N28Shard8
import Order67ResidualFifteenTripleS215N28Shard4
import Order67ResidualFifteenTripleS215N28Shard0
import Order67ResidualFifteenTripleS215N25Shard8
import Order67ResidualFifteenTripleS215N25Shard4
import Order67ResidualFifteenTripleS215N25Shard0
import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel6

/-! Checked selected-row certificates for one group of rooted cuts. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fifteenTripleWitnesses215_25 : List ResidualRootTripleWidthWitness := [([0, 2, 3, 3, 0, 0], [1, 2, 3], []),
    ([0, 2, 3, 4, 0, 0], [1, 3, 2], []),
    ([0, 2, 4, 3, 0, 0], [1, 2, 3], []),
    ([0, 3, 2, 3, 0, 0], [2, 1, 3], []),
    ([0, 3, 2, 4, 0, 0], [2, 3, 1], []),
    ([0, 3, 3, 2, 0, 0], [3, 1, 2], []),
    ([0, 3, 3, 3, 0, 0], [1, 2, 3], []),
    ([0, 3, 4, 2, 0, 0], [3, 2, 1], []),
    ([0, 4, 2, 3, 0, 0], [2, 1, 3], []),
    ([0, 4, 3, 2, 0, 0], [3, 1, 2], []),
    ([3, 0, 0, 0, 2, 4], [4, 5, 0], []),
    ([3, 0, 0, 0, 4, 2], [5, 4, 0], [])]

theorem fifteen_triple_witnesses_checked_215_25 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[25]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fifteenTripleWitnesses215_25 = true := by
  rw [show fifteenTripleWitnesses215_25 = fifteenTripleWitnesses215_25Shard0 ++ fifteenTripleWitnesses215_25Shard4 ++ fifteenTripleWitnesses215_25Shard8 from rfl]
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteenTripleWitnesses215_25Shard0_checked, fifteenTripleWitnesses215_25Shard4_checked, fifteenTripleWitnesses215_25Shard8_checked, Bool.true_and]

abbrev fifteenTripleWitnesses215_28 : List ResidualRootTripleWidthWitness := [([0, 4, 0, 3, 2, 0], [4, 1, 3], []),
    ([4, 4, 3, 3, 3, 3], [0, 1, 2, 3, 4, 5], []),
    ([4, 0, 3, 0, 0, 2], [5, 0, 2], []),
    ([4, 4, 3, 4, 2, 3], [4, 0, 1, 3, 2, 5], []),
    ([4, 4, 4, 3, 3, 2], [5, 0, 1, 2, 3, 4], []),
    ([4, 4, 4, 4, 2, 2], [4, 5, 0, 1, 2, 3], []),
    ([0, 5, 0, 3, 2, 0], [1, 4, 3], []),
    ([0, 6, 0, 0, 0, 0], [1], []),
    ([5, 0, 3, 0, 0, 2], [0, 5, 2], []),
    ([6, 0, 0, 0, 0, 0], [0], [])]

theorem fifteen_triple_witnesses_checked_215_28 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[28]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fifteenTripleWitnesses215_28 = true := by
  rw [show fifteenTripleWitnesses215_28 = fifteenTripleWitnesses215_28Shard0 ++ fifteenTripleWitnesses215_28Shard4 ++ fifteenTripleWitnesses215_28Shard8 from rfl]
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteenTripleWitnesses215_28Shard0_checked, fifteenTripleWitnesses215_28Shard4_checked, fifteenTripleWitnesses215_28Shard8_checked, Bool.true_and]

end Erdos151.Order67
