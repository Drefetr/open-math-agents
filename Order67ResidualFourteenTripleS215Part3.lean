import Order67ResidualFourteenTripleS215N5Shard4
import Order67ResidualFourteenTripleS215N5Shard0
import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel5

/-! Checked selected-row certificates for one group of rooted cuts. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fourteenTripleWitnesses215_5 : List ResidualRootTripleWidthWitness := [([4, 0, 2, 3, 0], [2, 0, 3], []),
    ([4, 2, 0, 0, 3], [1, 0, 4], []),
    ([4, 0, 3, 2, 0], [3, 0, 2], []),
    ([4, 3, 0, 0, 2], [4, 0, 1], []),
    ([5, 0, 2, 3, 0], [0, 2, 3], []),
    ([5, 0, 3, 2, 0], [0, 3, 2], []),
    ([5, 3, 0, 0, 2], [0, 4, 1], [])]

theorem fourteen_triple_witnesses_checked_215_5 :
    residualRootTripleWidthWitnessCheckWithOptions 8 5 (atlasLevel5Rows[5]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fourteenTripleWitnesses215_5 = true := by
  rw [show fourteenTripleWitnesses215_5 = fourteenTripleWitnesses215_5Shard0 ++ fourteenTripleWitnesses215_5Shard4 from rfl]
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fourteenTripleWitnesses215_5Shard0_checked, fourteenTripleWitnesses215_5Shard4_checked, Bool.true_and]

end Erdos151.Order67
