import Order67ResidualFourteenTripleS215N9Shard24
import Order67ResidualFourteenTripleS215N9Shard20
import Order67ResidualFourteenTripleS215N9Shard16
import Order67ResidualFourteenTripleS215N9Shard12
import Order67ResidualFourteenTripleS215N9Shard8
import Order67ResidualFourteenTripleS215N9Shard4
import Order67ResidualFourteenTripleS215N9Shard0
import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel5

/-! Checked selected-row certificates for one group of rooted cuts. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fourteenTripleWitnesses215_9 : List ResidualRootTripleWidthWitness := [([2, 2, 3, 3, 3], [0, 1, 2, 3, 4], []),
    ([2, 2, 3, 3, 4], [0, 1, 4, 2, 3], []),
    ([2, 2, 3, 4, 3], [0, 1, 3, 2, 4], []),
    ([2, 2, 4, 3, 3], [0, 1, 2, 3, 4], []),
    ([2, 3, 2, 3, 3], [0, 2, 1, 3, 4], []),
    ([2, 3, 2, 3, 4], [0, 2, 4, 1, 3], []),
    ([2, 3, 2, 4, 3], [0, 2, 3, 1, 4], []),
    ([2, 3, 3, 3, 3], [0, 1, 2, 3, 4], []),
    ([2, 4, 2, 3, 3], [0, 2, 1, 3, 4], []),
    ([3, 2, 3, 2, 3], [1, 3, 0, 2, 4], []),
    ([3, 2, 3, 2, 4], [1, 3, 4, 0, 2], []),
    ([3, 2, 3, 3, 3], [1, 0, 2, 3, 4], []),
    ([3, 2, 4, 2, 3], [1, 3, 2, 0, 4], []),
    ([3, 3, 2, 3, 2], [2, 4, 0, 1, 3], []),
    ([3, 3, 2, 3, 3], [2, 0, 1, 3, 4], []),
    ([3, 3, 2, 4, 2], [2, 4, 3, 0, 1], []),
    ([3, 3, 3, 2, 2], [3, 4, 0, 1, 2], []),
    ([3, 3, 3, 2, 3], [3, 0, 1, 2, 4], []),
    ([3, 3, 3, 3, 2], [4, 0, 1, 2, 3], []),
    ([3, 3, 4, 2, 2], [3, 4, 2, 0, 1], []),
    ([3, 4, 2, 3, 2], [2, 4, 1, 0, 3], []),
    ([3, 4, 3, 2, 2], [3, 4, 1, 0, 2], []),
    ([4, 2, 3, 2, 3], [1, 3, 0, 2, 4], []),
    ([4, 3, 2, 3, 2], [2, 4, 0, 1, 3], []),
    ([4, 3, 3, 2, 2], [3, 4, 0, 1, 2], [])]

theorem fourteen_triple_witnesses_checked_215_9 :
    residualRootTripleWidthWitnessCheckWithOptions 8 5 (atlasLevel5Rows[9]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fourteenTripleWitnesses215_9 = true := by
  rw [show fourteenTripleWitnesses215_9 = fourteenTripleWitnesses215_9Shard0 ++ fourteenTripleWitnesses215_9Shard4 ++ fourteenTripleWitnesses215_9Shard8 ++ fourteenTripleWitnesses215_9Shard12 ++ fourteenTripleWitnesses215_9Shard16 ++ fourteenTripleWitnesses215_9Shard20 ++ fourteenTripleWitnesses215_9Shard24 from rfl]
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fourteenTripleWitnesses215_9Shard0_checked, fourteenTripleWitnesses215_9Shard4_checked, fourteenTripleWitnesses215_9Shard8_checked, fourteenTripleWitnesses215_9Shard12_checked, fourteenTripleWitnesses215_9Shard16_checked, fourteenTripleWitnesses215_9Shard20_checked, fourteenTripleWitnesses215_9Shard24_checked, Bool.true_and]

end Erdos151.Order67
