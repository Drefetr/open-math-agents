import Order67ResidualFifteenFortyNineTripleS215N19Shard8
import Order67ResidualFifteenFortyNineTripleS215N19Shard4
import Order67ResidualFifteenFortyNineTripleS215N19Shard0
import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel6

/-! Checked selected-row certificates for one group of rooted cuts. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fifteenFortyNineTripleWitnesses215_19 : List ResidualRootTripleWidthWitness := [([4, 4, 3, 3, 3, 5], [5, 0, 1, 2, 3, 4], []),
    ([4, 4, 3, 3, 4, 4], [0, 1, 4, 5, 2, 3], []),
    ([4, 4, 3, 4, 3, 4], [0, 1, 3, 5, 2, 4], []),
    ([4, 4, 3, 4, 4, 3], [0, 1, 3, 4, 2, 5], []),
    ([4, 4, 3, 5, 0, 3], [3, 0, 1, 2, 5], []),
    ([4, 4, 4, 4, 3, 3], [0, 1, 2, 3, 4, 5], []),
    ([4, 5, 3, 3, 4, 3], [1, 0, 4, 2, 3, 5], []),
    ([4, 5, 3, 4, 3, 3], [1, 0, 3, 2, 4, 5], []),
    ([4, 5, 4, 3, 3, 0], [1, 0, 2, 3, 4], []),
    ([0, 6, 0, 0, 0, 0], [1], []),
    ([5, 5, 3, 3, 3, 3], [0, 1, 2, 3, 4, 5], [])]

theorem fifteen_forty_nine_triple_witnesses_checked_215_19 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[19]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fifteenFortyNineTripleWitnesses215_19 = true := by
  rw [show fifteenFortyNineTripleWitnesses215_19 = fifteenFortyNineTripleWitnesses215_19Shard0 ++ fifteenFortyNineTripleWitnesses215_19Shard4 ++ fifteenFortyNineTripleWitnesses215_19Shard8 from rfl]
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteenFortyNineTripleWitnesses215_19Shard0_checked, fifteenFortyNineTripleWitnesses215_19Shard4_checked, fifteenFortyNineTripleWitnesses215_19Shard8_checked, Bool.true_and]

end Erdos151.Order67
