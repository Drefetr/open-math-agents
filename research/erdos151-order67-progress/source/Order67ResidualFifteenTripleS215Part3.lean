import Order67ResidualFifteenTripleS215N24Shard12
import Order67ResidualFifteenTripleS215N24Shard8
import Order67ResidualFifteenTripleS215N24Shard4
import Order67ResidualFifteenTripleS215N24Shard0
import Order67ResidualFifteenTripleS215N23Shard8
import Order67ResidualFifteenTripleS215N23Shard4
import Order67ResidualFifteenTripleS215N23Shard0
import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel6

/-! Checked selected-row certificates for one group of rooted cuts. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fifteenTripleWitnesses215_23 : List ResidualRootTripleWidthWitness := [([0, 3, 3, 2, 0, 0], [3, 1, 2], []),
    ([0, 3, 3, 3, 0, 0], [1, 2, 3], []),
    ([4, 3, 3, 4, 0, 0], [0, 3, 1, 2], []),
    ([0, 3, 4, 2, 0, 0], [3, 2, 1], []),
    ([4, 0, 0, 0, 2, 3], [4, 0, 5], []),
    ([4, 0, 0, 0, 3, 2], [5, 0, 4], []),
    ([0, 3, 5, 2, 0, 0], [2, 3, 1], []),
    ([0, 4, 3, 2, 0, 0], [3, 1, 2], []),
    ([0, 5, 3, 2, 0, 0], [1, 3, 2], []),
    ([6, 0, 0, 0, 0, 0], [0], [])]

theorem fifteen_triple_witnesses_checked_215_23 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[23]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fifteenTripleWitnesses215_23 = true := by
  rw [show fifteenTripleWitnesses215_23 = fifteenTripleWitnesses215_23Shard0 ++ fifteenTripleWitnesses215_23Shard4 ++ fifteenTripleWitnesses215_23Shard8 from rfl]
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteenTripleWitnesses215_23Shard0_checked, fifteenTripleWitnesses215_23Shard4_checked, fifteenTripleWitnesses215_23Shard8_checked, Bool.true_and]

abbrev fifteenTripleWitnesses215_24 : List ResidualRootTripleWidthWitness := [([0, 3, 2, 3, 0, 0], [2, 1, 3], []),
    ([3, 0, 0, 0, 2, 4], [4, 5, 0], []),
    ([0, 3, 2, 4, 0, 0], [2, 3, 1], []),
    ([3, 0, 0, 0, 4, 2], [5, 4, 0], []),
    ([0, 3, 3, 2, 0, 0], [3, 1, 2], []),
    ([0, 3, 3, 3, 0, 0], [1, 2, 3], []),
    ([3, 0, 0, 0, 2, 3], [4, 0, 5], []),
    ([3, 0, 0, 0, 3, 2], [5, 0, 4], []),
    ([0, 3, 4, 2, 0, 0], [3, 2, 1], []),
    ([0, 4, 2, 3, 0, 0], [2, 1, 3], []),
    ([0, 4, 3, 2, 0, 0], [3, 1, 2], []),
    ([0, 5, 2, 3, 0, 0], [1, 2, 3], []),
    ([0, 5, 3, 2, 0, 0], [1, 3, 2], [])]

theorem fifteen_triple_witnesses_checked_215_24 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[24]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fifteenTripleWitnesses215_24 = true := by
  rw [show fifteenTripleWitnesses215_24 = fifteenTripleWitnesses215_24Shard0 ++ fifteenTripleWitnesses215_24Shard4 ++ fifteenTripleWitnesses215_24Shard8 ++ fifteenTripleWitnesses215_24Shard12 from rfl]
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteenTripleWitnesses215_24Shard0_checked, fifteenTripleWitnesses215_24Shard4_checked, fifteenTripleWitnesses215_24Shard8_checked, fifteenTripleWitnesses215_24Shard12_checked, Bool.true_and]

end Erdos151.Order67
