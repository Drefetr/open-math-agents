import Order67TriangleFreeAtlasFiniteCheck
import Order67TriangleFreeAtlasEightLevel4
import Order67TriangleFreeAtlasEightLevel5
import Order67TriangleFreeAtlasEightInsert4
open Erdos151.Order67
def rawLevel4AllChecks : Bool :=
  (List.finRange 7).all fun p =>
    (atlasLevel4Insertions[p.val]?.getD #[]).all fun row =>
      atlasPackedNatIsoCheck 4 (atlasLevel4Rows[p.val]?.getD #[])
        (atlasLevel5Rows[(atlasPackedChild row) % 14]?.getD #[]) row
theorem rawLevel4AllChecks_true : rawLevel4AllChecks = true := by decide +kernel
#print axioms rawLevel4AllChecks_true