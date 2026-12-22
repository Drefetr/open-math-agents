import Order67ResidualFifteenFortyNineTripleS215N32Shard12
import Order67ResidualFifteenFortyNineTripleS215N32Shard8
import Order67ResidualFifteenFortyNineTripleS215N32Shard4
import Order67ResidualFifteenFortyNineTripleS215N32Shard0
import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel6

/-! Checked selected-row certificates for one group of rooted cuts. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fifteenFortyNineTripleWitnesses215_32 : List ResidualRootTripleWidthWitness := [([4, 5, 3, 3, 0, 0], [1, 0, 2, 3], []),
    ([3, 3, 3, 4, 3, 4], [3, 5, 0, 1, 2, 4], []),
    ([0, 3, 0, 5, 2, 4], [3, 4, 5, 1], []),
    ([3, 3, 3, 5, 3, 3], [3, 0, 1, 2, 4, 5], []),
    ([0, 3, 4, 4, 2, 4], [4, 2, 3, 5, 1], [(1, 2, 3)]),
    ([3, 3, 4, 4, 3, 3], [2, 3, 0, 1, 4, 5], []),
    ([3, 4, 3, 4, 2, 4], [4, 1, 3, 5, 0, 2], [(1, 2, 3)]),
    ([3, 4, 3, 4, 3, 3], [1, 3, 0, 2, 4, 5], []),
    ([3, 4, 3, 4, 4, 2], [5, 1, 3, 4, 0, 2], []),
    ([3, 4, 0, 5, 2, 3], [3, 4, 1, 0, 5], []),
    ([3, 4, 0, 5, 3, 2], [3, 5, 1, 0, 4], []),
    ([3, 4, 4, 4, 2, 3], [4, 1, 2, 3, 0, 5], []),
    ([3, 4, 4, 4, 3, 2], [5, 1, 2, 3, 0, 4], []),
    ([3, 5, 3, 4, 2, 3], [1, 4, 3, 0, 2, 5], []),
    ([3, 5, 0, 4, 3, 2], [1, 5, 3, 0, 4], []),
    ([4, 4, 3, 4, 2, 3], [4, 0, 1, 3, 2, 5], [(1, 2, 3)])]

theorem fifteen_forty_nine_triple_witnesses_checked_215_32 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[32]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fifteenFortyNineTripleWitnesses215_32 = true := by
  rw [show fifteenFortyNineTripleWitnesses215_32 = fifteenFortyNineTripleWitnesses215_32Shard0 ++ fifteenFortyNineTripleWitnesses215_32Shard4 ++ fifteenFortyNineTripleWitnesses215_32Shard8 ++ fifteenFortyNineTripleWitnesses215_32Shard12 from rfl]
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteenFortyNineTripleWitnesses215_32Shard0_checked, fifteenFortyNineTripleWitnesses215_32Shard4_checked, fifteenFortyNineTripleWitnesses215_32Shard8_checked, fifteenFortyNineTripleWitnesses215_32Shard12_checked, Bool.true_and]

end Erdos151.Order67
