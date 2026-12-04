import Order67ResidualRootTripleWidths
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67TriangleFreeAtlasEightLevel5

/-! Checked selected-row certificates for one group of rooted cuts. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fourteenTripleWitnesses215_3 : List ResidualRootTripleWidthWitness := [([4, 3, 3, 3, 3], [0, 1, 2, 3, 4], []),
    ([4, 3, 3, 3, 4], [0, 4, 1, 2, 3], []),
    ([4, 3, 3, 4, 3], [0, 3, 1, 2, 4], []),
    ([4, 3, 4, 3, 3], [0, 2, 1, 3, 4], []),
    ([4, 4, 3, 3, 3], [0, 1, 2, 3, 4], []),
    ([5, 3, 3, 3, 3], [0, 1, 2, 3, 4], [])]

theorem fourteen_triple_witnesses_checked_215_3 :
    residualRootTripleWidthWitnessCheckWithOptions 8 5 (atlasLevel5Rows[3]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215 fourteenTripleWitnesses215_3 = true := by
  decide +kernel

end Erdos151.Order67
