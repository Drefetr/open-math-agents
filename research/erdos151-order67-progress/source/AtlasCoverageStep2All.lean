import Order67TriangleFreeAtlasFiniteCheck
import Order67TriangleFreeAtlasEightLevel2
import Order67TriangleFreeAtlasEightInsert2
open Erdos151.Order67
set_option maxRecDepth 10000
def rawCoverageStep2AllChecks : Bool :=
  (List.finRange 2).all fun p =>
    atlasParentRangeCoverageCheck (atlasGraphOfRows (n := 2)
      (atlasLevel2Rows[p.val]?.getD #[]))
      ((atlasLevel2Insertions[p.val]?.getD #[]).toList.map (atlasPackedMaskSet 2))
theorem rawCoverageStep2AllChecks_true : rawCoverageStep2AllChecks = true := by decide +kernel
#print axioms rawCoverageStep2AllChecks_true