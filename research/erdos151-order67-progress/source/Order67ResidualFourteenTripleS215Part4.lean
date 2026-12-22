import Order67ResidualFourteenTripleS215N7Shard12
import Order67ResidualFourteenTripleS215N7Shard8
import Order67ResidualFourteenTripleS215N7Shard4
import Order67ResidualFourteenTripleS215N7Shard0
import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel5

/-! Checked selected-row certificates for one group of rooted cuts. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fourteenTripleWitnesses215_7 : List ResidualRootTripleWidthWitness := [([3, 0, 3, 3, 0], [0, 2, 3], []),
    ([3, 3, 0, 4, 2], [4, 3, 0, 1], []),
    ([3, 3, 3, 4, 3], [3, 0, 1, 2, 4], []),
    ([3, 3, 0, 5, 2], [3, 4, 0, 1], []),
    ([3, 3, 4, 0, 2], [4, 2, 0, 1], []),
    ([3, 3, 4, 3, 3], [2, 0, 1, 3, 4], []),
    ([3, 3, 5, 0, 2], [2, 4, 0, 1], []),
    ([3, 4, 3, 4, 2], [4, 1, 3, 0, 2], []),
    ([3, 4, 4, 3, 2], [4, 1, 2, 0, 3], []),
    ([0, 3, 3, 3, 0], [1, 2, 3], []),
    ([4, 3, 3, 4, 2], [4, 0, 3, 1, 2], []),
    ([4, 3, 4, 3, 2], [4, 0, 2, 1, 3], []),
    ([4, 4, 3, 3, 0], [0, 1, 2, 3], [])]

theorem fourteen_triple_witnesses_checked_215_7 :
    residualRootTripleWidthWitnessCheckWithOptions 8 5 (atlasLevel5Rows[7]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fourteenTripleWitnesses215_7 = true := by
  rw [show fourteenTripleWitnesses215_7 = fourteenTripleWitnesses215_7Shard0 ++ fourteenTripleWitnesses215_7Shard4 ++ fourteenTripleWitnesses215_7Shard8 ++ fourteenTripleWitnesses215_7Shard12 from rfl]
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fourteenTripleWitnesses215_7Shard0_checked, fourteenTripleWitnesses215_7Shard4_checked, fourteenTripleWitnesses215_7Shard8_checked, fourteenTripleWitnesses215_7Shard12_checked, Bool.true_and]

end Erdos151.Order67
