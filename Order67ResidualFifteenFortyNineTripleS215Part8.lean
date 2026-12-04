import Order67ResidualFifteenFortyNineTripleS215N31Shard4
import Order67ResidualFifteenFortyNineTripleS215N31Shard0
import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel6

/-! Checked selected-row certificates for one group of rooted cuts. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fifteenFortyNineTripleWitnesses215_31 : List ResidualRootTripleWidthWitness := [([3, 3, 3, 3, 4, 4], [4, 5, 0, 1, 2, 3], []),
    ([3, 3, 3, 4, 3, 4], [3, 5, 0, 1, 2, 4], []),
    ([3, 3, 4, 4, 3, 3], [2, 3, 0, 1, 4, 5], [(1, 3, 4)]),
    ([3, 4, 3, 4, 2, 4], [4, 1, 3, 5, 0, 2], []),
    ([3, 4, 4, 3, 3, 3], [1, 2, 0, 3, 4, 5], []),
    ([3, 4, 4, 4, 2, 3], [4, 1, 2, 3, 0, 5], [(1, 3, 4)]),
    ([4, 4, 4, 4, 2, 2], [4, 5, 0, 1, 2, 3], [(1, 3, 4)])]

theorem fifteen_forty_nine_triple_witnesses_checked_215_31 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[31]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fifteenFortyNineTripleWitnesses215_31 = true := by
  rw [show fifteenFortyNineTripleWitnesses215_31 = fifteenFortyNineTripleWitnesses215_31Shard0 ++ fifteenFortyNineTripleWitnesses215_31Shard4 from rfl]
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteenFortyNineTripleWitnesses215_31Shard0_checked, fifteenFortyNineTripleWitnesses215_31Shard4_checked, Bool.true_and]

end Erdos151.Order67
