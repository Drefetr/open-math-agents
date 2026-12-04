import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel6

/-! One batch of checked selected-row witnesses. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fifteenFortyNineTripleWitnesses215_18Shard12 : List ResidualRootTripleWidthWitness := [([5, 3, 4, 3, 4, 0], [0, 2, 4, 1, 3], [])]

theorem fifteenFortyNineTripleWitnesses215_18Shard12_checked :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[18]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fifteenFortyNineTripleWitnesses215_18Shard12 = true := by
  decide +kernel

end Erdos151.Order67
