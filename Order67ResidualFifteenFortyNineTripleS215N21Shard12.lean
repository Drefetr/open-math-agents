import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel6

/-! One batch of checked selected-row witnesses. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fifteenFortyNineTripleWitnesses215_21Shard12 : List ResidualRootTripleWidthWitness := [([5, 5, 4, 3, 3, 2], [0, 1, 5, 2, 3, 4], [])]

theorem fifteenFortyNineTripleWitnesses215_21Shard12_checked :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[21]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fifteenFortyNineTripleWitnesses215_21Shard12 = true := by
  decide +kernel

end Erdos151.Order67
