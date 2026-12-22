import Order67TriangleFreeAtlasFiniteCheck
import Order67TriangleFreeAtlasEightLevel6
import Order67TriangleFreeAtlasEightInsert6
open Erdos151.Order67
set_option maxRecDepth 10000
def rawCoverageStep6AllChecks : Bool :=
  (List.finRange 38).all fun p =>
    atlasParentRangeCoverageCheck (atlasGraphOfRows (n := 6)
      (atlasLevel6Rows[p.val]?.getD #[]))
      ((atlasLevel6Insertions[p.val]?.getD #[]).toList.map (atlasPackedMaskSet 6))
theorem rawCoverageStep6AllChecks_true : rawCoverageStep6AllChecks = true := by decide +kernel
#print axioms rawCoverageStep6AllChecks_true