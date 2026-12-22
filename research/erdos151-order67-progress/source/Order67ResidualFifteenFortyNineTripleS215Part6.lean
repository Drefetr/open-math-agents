import Order67ResidualFifteenFortyNineTripleS215N23Shard4
import Order67ResidualFifteenFortyNineTripleS215N23Shard0
import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel6

/-! Checked selected-row certificates for one group of rooted cuts. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fifteenFortyNineTripleWitnesses215_23 : List ResidualRootTripleWidthWitness := [([5, 0, 0, 0, 2, 3], [0, 4, 5], []),
    ([4, 3, 4, 3, 2, 4], [4, 0, 2, 5, 1, 3], []),
    ([4, 3, 4, 3, 3, 3], [0, 2, 1, 3, 4, 5], []),
    ([4, 4, 4, 2, 2, 4], [3, 4, 0, 1, 2, 5], []),
    ([4, 4, 4, 2, 3, 3], [3, 0, 1, 2, 4, 5], [])]

theorem fifteen_forty_nine_triple_witnesses_checked_215_23 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[23]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fifteenFortyNineTripleWitnesses215_23 = true := by
  rw [show fifteenFortyNineTripleWitnesses215_23 = fifteenFortyNineTripleWitnesses215_23Shard0 ++ fifteenFortyNineTripleWitnesses215_23Shard4 from rfl]
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteenFortyNineTripleWitnesses215_23Shard0_checked, fifteenFortyNineTripleWitnesses215_23Shard4_checked, Bool.true_and]

abbrev fifteenFortyNineTripleWitnesses215_24 : List ResidualRootTripleWidthWitness := []

theorem fifteen_forty_nine_triple_witnesses_checked_215_24 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[24]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fifteenFortyNineTripleWitnesses215_24 = true := by
  decide +kernel

abbrev fifteenFortyNineTripleWitnesses215_25 : List ResidualRootTripleWidthWitness := []

theorem fifteen_forty_nine_triple_witnesses_checked_215_25 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[25]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fifteenFortyNineTripleWitnesses215_25 = true := by
  decide +kernel

end Erdos151.Order67
