import Order67TriangleFreeAtlasFiniteCheck
import Order67TriangleFreeAtlasEightLevel3
import Order67TriangleFreeAtlasEightInsert3
open Erdos151.Order67
set_option maxRecDepth 10000
def rawCoverageStep3AllChecks : Bool :=
  (List.finRange 3).all fun p =>
    atlasParentRangeCoverageCheck (atlasGraphOfRows (n := 3)
      (atlasLevel3Rows[p.val]?.getD #[]))
      ((atlasLevel3Insertions[p.val]?.getD #[]).toList.map (atlasPackedMaskSet 3))
theorem rawCoverageStep3AllChecks_true : rawCoverageStep3AllChecks = true := by decide +kernel
#print axioms rawCoverageStep3AllChecks_true