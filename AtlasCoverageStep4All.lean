import Order67TriangleFreeAtlasFiniteCheck
import Order67TriangleFreeAtlasEightLevel4
import Order67TriangleFreeAtlasEightInsert4
open Erdos151.Order67
set_option maxRecDepth 10000
def rawCoverageStep4AllChecks : Bool :=
  (List.finRange 7).all fun p =>
    atlasParentRangeCoverageCheck (atlasGraphOfRows (n := 4)
      (atlasLevel4Rows[p.val]?.getD #[]))
      ((atlasLevel4Insertions[p.val]?.getD #[]).toList.map (atlasPackedMaskSet 4))
theorem rawCoverageStep4AllChecks_true : rawCoverageStep4AllChecks = true := by decide +kernel
#print axioms rawCoverageStep4AllChecks_true