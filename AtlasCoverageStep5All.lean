import Order67TriangleFreeAtlasFiniteCheck
import Order67TriangleFreeAtlasEightLevel5
import Order67TriangleFreeAtlasEightInsert5
open Erdos151.Order67
set_option maxRecDepth 10000
def rawCoverageStep5AllChecks : Bool :=
  (List.finRange 14).all fun p =>
    atlasParentRangeCoverageCheck (atlasGraphOfRows (n := 5)
      (atlasLevel5Rows[p.val]?.getD #[]))
      ((atlasLevel5Insertions[p.val]?.getD #[]).toList.map (atlasPackedMaskSet 5))
theorem rawCoverageStep5AllChecks_true : rawCoverageStep5AllChecks = true := by decide +kernel
#print axioms rawCoverageStep5AllChecks_true