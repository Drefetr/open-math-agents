import Order67ResidualFifteenTripleS215N32Shard20
import Order67ResidualFifteenTripleS215N32Shard16
import Order67ResidualFifteenTripleS215N32Shard12
import Order67ResidualFifteenTripleS215N32Shard8
import Order67ResidualFifteenTripleS215N32Shard4
import Order67ResidualFifteenTripleS215N32Shard0
import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel6

/-! Checked selected-row certificates for one group of rooted cuts. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fifteenTripleWitnesses215_32 : List ResidualRootTripleWidthWitness := [([3, 0, 3, 3, 0, 0], [0, 2, 3], []),
    ([3, 3, 3, 4, 2, 4], [4, 3, 5, 0, 1, 2], []),
    ([3, 3, 3, 4, 3, 3], [3, 0, 1, 2, 4, 5], []),
    ([3, 3, 3, 4, 4, 2], [5, 3, 4, 0, 1, 2], []),
    ([3, 3, 0, 5, 2, 3], [3, 4, 0, 1, 5], []),
    ([3, 3, 0, 5, 3, 2], [3, 5, 0, 1, 4], []),
    ([3, 3, 4, 3, 2, 4], [4, 2, 5, 0, 1, 3], []),
    ([3, 3, 4, 3, 3, 3], [2, 0, 1, 3, 4, 5], []),
    ([3, 3, 4, 3, 4, 2], [5, 2, 4, 0, 1, 3], []),
    ([3, 3, 4, 4, 2, 3], [4, 2, 3, 0, 1, 5], []),
    ([3, 3, 4, 4, 3, 2], [5, 2, 3, 0, 1, 4], []),
    ([3, 3, 5, 0, 2, 3], [2, 4, 0, 1, 5], []),
    ([3, 3, 5, 0, 3, 2], [2, 5, 0, 1, 4], []),
    ([3, 4, 3, 4, 2, 3], [4, 1, 3, 0, 2, 5], []),
    ([3, 4, 3, 4, 3, 2], [5, 1, 3, 0, 2, 4], []),
    ([3, 4, 4, 3, 2, 3], [4, 1, 2, 0, 3, 5], []),
    ([3, 4, 4, 3, 3, 2], [5, 1, 2, 0, 3, 4], []),
    ([0, 3, 3, 3, 0, 0], [1, 2, 3], []),
    ([4, 3, 3, 4, 2, 3], [4, 0, 3, 1, 2, 5], []),
    ([4, 3, 3, 4, 3, 2], [5, 0, 3, 1, 2, 4], []),
    ([4, 3, 4, 3, 2, 3], [4, 0, 2, 1, 3, 5], []),
    ([4, 3, 4, 3, 3, 2], [5, 0, 2, 1, 3, 4], []),
    ([4, 4, 3, 3, 0, 0], [0, 1, 2, 3], [])]

theorem fifteen_triple_witnesses_checked_215_32 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[32]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fifteenTripleWitnesses215_32 = true := by
  rw [show fifteenTripleWitnesses215_32 = fifteenTripleWitnesses215_32Shard0 ++ fifteenTripleWitnesses215_32Shard4 ++ fifteenTripleWitnesses215_32Shard8 ++ fifteenTripleWitnesses215_32Shard12 ++ fifteenTripleWitnesses215_32Shard16 ++ fifteenTripleWitnesses215_32Shard20 from rfl]
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteenTripleWitnesses215_32Shard0_checked, fifteenTripleWitnesses215_32Shard4_checked, fifteenTripleWitnesses215_32Shard8_checked, fifteenTripleWitnesses215_32Shard12_checked, fifteenTripleWitnesses215_32Shard16_checked, fifteenTripleWitnesses215_32Shard20_checked, Bool.true_and]

end Erdos151.Order67
