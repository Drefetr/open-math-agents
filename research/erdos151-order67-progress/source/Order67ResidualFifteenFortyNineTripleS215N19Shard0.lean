import Order67ResidualFifteenFortyNineTripleS215N19Witness0
import Order67ResidualFifteenFortyNineTripleS215N19Witness1
import Order67ResidualFifteenFortyNineTripleS215N19Witness2
import Order67ResidualFifteenFortyNineTripleS215N19Witness3
import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel6

/-! One batch of checked selected-row witnesses. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fifteenFortyNineTripleWitnesses215_19Shard0 : List ResidualRootTripleWidthWitness := [([4, 4, 3, 3, 3, 5], [5, 0, 1, 2, 3, 4], []),
    ([4, 4, 3, 3, 4, 4], [0, 1, 4, 5, 2, 3], []),
    ([4, 4, 3, 4, 3, 4], [0, 1, 3, 5, 2, 4], []),
    ([4, 4, 3, 4, 4, 3], [0, 1, 3, 4, 2, 5], [])]

theorem fifteenFortyNineTripleWitnesses215_19Shard0_checked :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[19]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fifteenFortyNineTripleWitnesses215_19Shard0 = true := by
  rw [show fifteenFortyNineTripleWitnesses215_19Shard0 = [fifteenFortyNineTripleWitness215_19_0] ++ [fifteenFortyNineTripleWitness215_19_1] ++ [fifteenFortyNineTripleWitness215_19_2] ++ [fifteenFortyNineTripleWitness215_19_3] from rfl]
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteenFortyNineTripleWitness215_19_0_checked, fifteenFortyNineTripleWitness215_19_1_checked, fifteenFortyNineTripleWitness215_19_2_checked, fifteenFortyNineTripleWitness215_19_3_checked, Bool.true_and]

end Erdos151.Order67
