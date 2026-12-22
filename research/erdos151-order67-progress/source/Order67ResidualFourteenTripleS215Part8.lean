import Order67ResidualFourteenTripleS215N11Shard4
import Order67ResidualFourteenTripleS215N11Shard0
import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel5

/-! Checked selected-row certificates for one group of rooted cuts. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fourteenTripleWitnesses215_11 : List ResidualRootTripleWidthWitness := [([3, 0, 2, 3, 0], [2, 0, 3], []),
    ([3, 0, 2, 4, 0], [2, 3, 0], []),
    ([3, 0, 3, 2, 0], [3, 0, 2], []),
    ([3, 0, 3, 3, 0], [0, 2, 3], []),
    ([3, 0, 4, 2, 0], [3, 2, 0], []),
    ([4, 0, 2, 3, 0], [2, 0, 3], []),
    ([4, 0, 3, 2, 0], [3, 0, 2], [])]

theorem fourteen_triple_witnesses_checked_215_11 :
    residualRootTripleWidthWitnessCheckWithOptions 8 5 (atlasLevel5Rows[11]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fourteenTripleWitnesses215_11 = true := by
  rw [show fourteenTripleWitnesses215_11 = fourteenTripleWitnesses215_11Shard0 ++ fourteenTripleWitnesses215_11Shard4 from rfl]
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fourteenTripleWitnesses215_11Shard0_checked, fourteenTripleWitnesses215_11Shard4_checked, Bool.true_and]

abbrev fourteenTripleWitnesses215_13 : List ResidualRootTripleWidthWitness := [([2, 3, 3, 0, 0], [0, 1, 2], []),
    ([3, 2, 3, 0, 0], [1, 0, 2], []),
    ([3, 3, 2, 0, 0], [2, 0, 1], [])]

theorem fourteen_triple_witnesses_checked_215_13 :
    residualRootTripleWidthWitnessCheckWithOptions 8 5 (atlasLevel5Rows[13]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fourteenTripleWitnesses215_13 = true := by
  decide +kernel

end Erdos151.Order67
