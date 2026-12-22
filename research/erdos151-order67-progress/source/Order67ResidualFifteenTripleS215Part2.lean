import Order67ResidualFifteenTripleS215N21Shard4
import Order67ResidualFifteenTripleS215N21Shard0
import Order67ResidualFifteenTripleS215N20Shard8
import Order67ResidualFifteenTripleS215N20Shard4
import Order67ResidualFifteenTripleS215N20Shard0
import Order67ResidualFifteenTripleS215N19Shard4
import Order67ResidualFifteenTripleS215N19Shard0
import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel6

/-! Checked selected-row certificates for one group of rooted cuts. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fifteenTripleWitnesses215_19 : List ResidualRootTripleWidthWitness := [([4, 4, 3, 3, 3, 4], [0, 1, 5, 2, 3, 4], []),
    ([4, 4, 3, 3, 4, 3], [0, 1, 4, 2, 3, 5], []),
    ([4, 4, 3, 4, 3, 3], [0, 1, 3, 2, 4, 5], []),
    ([4, 4, 4, 3, 3, 3], [0, 1, 2, 3, 4, 5], []),
    ([4, 5, 3, 3, 3, 0], [1, 0, 2, 3, 4], []),
    ([5, 4, 3, 3, 0, 3], [0, 1, 2, 3, 5], [])]

theorem fifteen_triple_witnesses_checked_215_19 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[19]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fifteenTripleWitnesses215_19 = true := by
  rw [show fifteenTripleWitnesses215_19 = fifteenTripleWitnesses215_19Shard0 ++ fifteenTripleWitnesses215_19Shard4 from rfl]
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteenTripleWitnesses215_19Shard0_checked, fifteenTripleWitnesses215_19Shard4_checked, Bool.true_and]

abbrev fifteenTripleWitnesses215_20 : List ResidualRootTripleWidthWitness := [([3, 0, 0, 3, 3, 0], [0, 3, 4], []),
    ([3, 3, 3, 3, 4, 4], [4, 5, 0, 1, 2, 3], []),
    ([0, 3, 3, 0, 0, 3], [1, 2, 5], []),
    ([3, 3, 3, 4, 3, 4], [3, 5, 0, 1, 2, 4], []),
    ([3, 3, 4, 3, 4, 3], [2, 4, 0, 1, 3, 5], []),
    ([3, 3, 4, 4, 3, 3], [2, 3, 0, 1, 4, 5], []),
    ([3, 4, 3, 3, 4, 3], [1, 4, 0, 2, 3, 5], []),
    ([3, 4, 3, 4, 3, 3], [1, 3, 0, 2, 4, 5], []),
    ([4, 3, 3, 3, 3, 4], [0, 5, 1, 2, 3, 4], []),
    ([4, 3, 4, 3, 3, 3], [0, 2, 1, 3, 4, 5], []),
    ([4, 4, 3, 3, 3, 3], [0, 1, 2, 3, 4, 5], [])]

theorem fifteen_triple_witnesses_checked_215_20 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[20]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fifteenTripleWitnesses215_20 = true := by
  rw [show fifteenTripleWitnesses215_20 = fifteenTripleWitnesses215_20Shard0 ++ fifteenTripleWitnesses215_20Shard4 ++ fifteenTripleWitnesses215_20Shard8 from rfl]
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteenTripleWitnesses215_20Shard0_checked, fifteenTripleWitnesses215_20Shard4_checked, fifteenTripleWitnesses215_20Shard8_checked, Bool.true_and]

abbrev fifteenTripleWitnesses215_21 : List ResidualRootTripleWidthWitness := [([4, 4, 4, 3, 3, 3], [0, 1, 2, 3, 4, 5], []),
    ([4, 4, 4, 3, 4, 2], [5, 0, 1, 2, 4, 3], []),
    ([4, 4, 4, 4, 3, 2], [5, 0, 1, 2, 3, 4], []),
    ([4, 4, 5, 3, 3, 2], [2, 5, 0, 1, 3, 4], []),
    ([4, 5, 4, 3, 3, 2], [1, 5, 0, 2, 3, 4], []),
    ([5, 4, 4, 3, 3, 2], [0, 5, 1, 2, 3, 4], [])]

theorem fifteen_triple_witnesses_checked_215_21 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[21]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fifteenTripleWitnesses215_21 = true := by
  rw [show fifteenTripleWitnesses215_21 = fifteenTripleWitnesses215_21Shard0 ++ fifteenTripleWitnesses215_21Shard4 from rfl]
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteenTripleWitnesses215_21Shard0_checked, fifteenTripleWitnesses215_21Shard4_checked, Bool.true_and]

end Erdos151.Order67
