import Order67ResidualFifteenFortyNineTripleS215N28Shard4
import Order67ResidualFifteenFortyNineTripleS215N28Shard0
import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel6

/-! Checked selected-row certificates for one group of rooted cuts. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fifteenFortyNineTripleWitnesses215_28 : List ResidualRootTripleWidthWitness := [([4, 4, 0, 4, 2, 0], [4, 0, 1, 3], [(0, 1, 3)]),
    ([4, 5, 4, 0, 0, 2], [1, 5, 0, 2], [(0, 1, 2)]),
    ([5, 4, 0, 3, 3, 0], [0, 1, 3, 4], [(0, 1, 3), (1, 3, 4)]),
    ([4, 4, 3, 3, 3, 4], [0, 1, 5, 2, 3, 4], [(0, 1, 3)]),
    ([4, 4, 3, 4, 3, 3], [0, 1, 3, 2, 4, 5], [(0, 1, 2)]),
    ([4, 4, 3, 5, 2, 3], [3, 4, 0, 1, 2, 5], [(0, 1, 2)])]

theorem fifteen_forty_nine_triple_witnesses_checked_215_28 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[28]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fifteenFortyNineTripleWitnesses215_28 = true := by
  rw [show fifteenFortyNineTripleWitnesses215_28 = fifteenFortyNineTripleWitnesses215_28Shard0 ++ fifteenFortyNineTripleWitnesses215_28Shard4 from rfl]
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteenFortyNineTripleWitnesses215_28Shard0_checked, fifteenFortyNineTripleWitnesses215_28Shard4_checked, Bool.true_and]

end Erdos151.Order67
