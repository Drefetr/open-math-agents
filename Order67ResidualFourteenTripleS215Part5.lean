import Order67ResidualFourteenTripleS215N8Shard12
import Order67ResidualFourteenTripleS215N8Shard8
import Order67ResidualFourteenTripleS215N8Shard4
import Order67ResidualFourteenTripleS215N8Shard0
import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel5

/-! Checked selected-row certificates for one group of rooted cuts. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fourteenTripleWitnesses215_8 : List ResidualRootTripleWidthWitness := [([3, 3, 2, 3, 0], [2, 0, 1, 3], []),
    ([3, 3, 0, 0, 2], [4, 0, 1], []),
    ([3, 3, 0, 0, 3], [0, 1, 4], []),
    ([3, 3, 3, 2, 0], [3, 0, 1, 2], []),
    ([3, 4, 0, 0, 2], [4, 1, 0], []),
    ([3, 4, 2, 3, 3], [2, 1, 0, 3, 4], []),
    ([3, 4, 3, 2, 0], [3, 1, 0, 2], []),
    ([3, 5, 0, 0, 2], [1, 4, 0], []),
    ([4, 3, 0, 0, 2], [4, 0, 1], []),
    ([4, 3, 2, 3, 0], [2, 0, 1, 3], []),
    ([4, 3, 3, 2, 3], [3, 0, 1, 2, 4], []),
    ([4, 4, 2, 3, 2], [2, 4, 0, 1, 3], []),
    ([4, 4, 3, 2, 2], [3, 4, 0, 1, 2], []),
    ([5, 3, 0, 0, 2], [0, 4, 1], [])]

theorem fourteen_triple_witnesses_checked_215_8 :
    residualRootTripleWidthWitnessCheckWithOptions 8 5 (atlasLevel5Rows[8]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fourteenTripleWitnesses215_8 = true := by
  rw [show fourteenTripleWitnesses215_8 = fourteenTripleWitnesses215_8Shard0 ++ fourteenTripleWitnesses215_8Shard4 ++ fourteenTripleWitnesses215_8Shard8 ++ fourteenTripleWitnesses215_8Shard12 from rfl]
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fourteenTripleWitnesses215_8Shard0_checked, fourteenTripleWitnesses215_8Shard4_checked, fourteenTripleWitnesses215_8Shard8_checked, fourteenTripleWitnesses215_8Shard12_checked, Bool.true_and]

end Erdos151.Order67
