import Order67ResidualFourteenTripleS215N4Shard8
import Order67ResidualFourteenTripleS215N4Shard4
import Order67ResidualFourteenTripleS215N4Shard0
import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel5

/-! Checked selected-row certificates for one group of rooted cuts. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fourteenTripleWitnesses215_4 : List ResidualRootTripleWidthWitness := [([4, 0, 3, 2, 0], [3, 0, 2], []),
    ([4, 3, 0, 0, 2], [4, 0, 1], []),
    ([4, 3, 3, 3, 3], [0, 1, 2, 3, 4], [(0, 1, 2)]),
    ([4, 3, 4, 2, 0], [3, 0, 2, 1], [(0, 1, 2)]),
    ([4, 4, 3, 0, 2], [4, 0, 1, 2], [(0, 1, 2)]),
    ([4, 4, 4, 2, 0], [3, 0, 1, 2], [(0, 1, 2)]),
    ([5, 3, 0, 0, 2], [0, 4, 1], []),
    ([5, 0, 3, 2, 0], [0, 3, 2], []),
    ([6, 0, 0, 0, 0], [0], [])]

theorem fourteen_triple_witnesses_checked_215_4 :
    residualRootTripleWidthWitnessCheckWithOptions 8 5 (atlasLevel5Rows[4]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fourteenTripleWitnesses215_4 = true := by
  rw [show fourteenTripleWitnesses215_4 = fourteenTripleWitnesses215_4Shard0 ++ fourteenTripleWitnesses215_4Shard4 ++ fourteenTripleWitnesses215_4Shard8 from rfl]
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fourteenTripleWitnesses215_4Shard0_checked, fourteenTripleWitnesses215_4Shard4_checked, fourteenTripleWitnesses215_4Shard8_checked, Bool.true_and]

end Erdos151.Order67
