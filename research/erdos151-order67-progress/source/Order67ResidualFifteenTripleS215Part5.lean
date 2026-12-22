import Order67ResidualFifteenTripleS215N31Shard8
import Order67ResidualFifteenTripleS215N31Shard4
import Order67ResidualFifteenTripleS215N31Shard0
import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel6

/-! Checked selected-row certificates for one group of rooted cuts. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fifteenTripleWitnesses215_31 : List ResidualRootTripleWidthWitness := [([0, 3, 0, 3, 3, 0], [1, 3, 4], []),
    ([3, 0, 3, 0, 0, 3], [0, 2, 5], []),
    ([0, 3, 0, 4, 2, 0], [4, 3, 1], []),
    ([3, 0, 3, 0, 0, 2], [5, 0, 2], []),
    ([0, 3, 0, 5, 2, 0], [3, 4, 1], []),
    ([0, 3, 0, 3, 2, 0], [4, 1, 3], []),
    ([3, 0, 4, 0, 0, 2], [5, 2, 0], []),
    ([3, 0, 5, 0, 0, 2], [2, 5, 0], []),
    ([0, 4, 0, 3, 2, 0], [4, 1, 3], []),
    ([0, 5, 0, 3, 2, 0], [1, 4, 3], []),
    ([4, 0, 3, 0, 0, 2], [5, 0, 2], []),
    ([5, 0, 3, 0, 0, 2], [0, 5, 2], [])]

theorem fifteen_triple_witnesses_checked_215_31 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[31]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fifteenTripleWitnesses215_31 = true := by
  rw [show fifteenTripleWitnesses215_31 = fifteenTripleWitnesses215_31Shard0 ++ fifteenTripleWitnesses215_31Shard4 ++ fifteenTripleWitnesses215_31Shard8 from rfl]
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteenTripleWitnesses215_31Shard0_checked, fifteenTripleWitnesses215_31Shard4_checked, fifteenTripleWitnesses215_31Shard8_checked, Bool.true_and]

end Erdos151.Order67
