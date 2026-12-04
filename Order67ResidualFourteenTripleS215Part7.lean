import Order67ResidualFourteenTripleS215N10Shard12
import Order67ResidualFourteenTripleS215N10Shard8
import Order67ResidualFourteenTripleS215N10Shard4
import Order67ResidualFourteenTripleS215N10Shard0
import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel5

/-! Checked selected-row certificates for one group of rooted cuts. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fourteenTripleWitnesses215_10 : List ResidualRootTripleWidthWitness := [([0, 3, 3, 2, 0], [3, 1, 2], []),
    ([3, 3, 3, 0, 0], [0, 1, 2], []),
    ([0, 3, 4, 2, 0], [3, 2, 1], []),
    ([3, 3, 4, 3, 2], [4, 2, 0, 1, 3], [(0, 1, 2)]),
    ([0, 3, 5, 2, 0], [2, 3, 1], []),
    ([0, 4, 3, 2, 0], [3, 1, 2], []),
    ([3, 4, 3, 3, 2], [4, 1, 0, 2, 3], [(0, 1, 2)]),
    ([3, 4, 4, 2, 0], [3, 1, 2, 0], [(0, 1, 2)]),
    ([0, 5, 3, 2, 0], [1, 3, 2], []),
    ([0, 3, 3, 3, 0], [1, 2, 3], []),
    ([4, 3, 3, 4, 0], [0, 3, 1, 2], []),
    ([4, 3, 4, 3, 1], [4, 0, 2, 1, 3], [(0, 1, 2)]),
    ([4, 4, 3, 3, 1], [4, 0, 1, 2, 3], [(0, 1, 2)]),
    ([4, 4, 4, 2, 0], [3, 0, 1, 2], [(0, 1, 2)]),
    ([6, 0, 0, 0, 0], [0], [])]

theorem fourteen_triple_witnesses_checked_215_10 :
    residualRootTripleWidthWitnessCheckWithOptions 8 5 (atlasLevel5Rows[10]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fourteenTripleWitnesses215_10 = true := by
  rw [show fourteenTripleWitnesses215_10 = fourteenTripleWitnesses215_10Shard0 ++ fourteenTripleWitnesses215_10Shard4 ++ fourteenTripleWitnesses215_10Shard8 ++ fourteenTripleWitnesses215_10Shard12 from rfl]
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fourteenTripleWitnesses215_10Shard0_checked, fourteenTripleWitnesses215_10Shard4_checked, fourteenTripleWitnesses215_10Shard8_checked, fourteenTripleWitnesses215_10Shard12_checked, Bool.true_and]

end Erdos151.Order67
