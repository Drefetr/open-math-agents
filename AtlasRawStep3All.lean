import Order67TriangleFreeAtlasFiniteCheck
import Order67TriangleFreeAtlasEightLevel3
import Order67TriangleFreeAtlasEightLevel4
import Order67TriangleFreeAtlasEightInsert3
open Erdos151.Order67
def rawLevel3AllChecks : Bool :=
  (List.finRange 3).all fun p =>
    (atlasLevel3Insertions[p.val]?.getD #[]).all fun row =>
      atlasPackedNatIsoCheck 3 (atlasLevel3Rows[p.val]?.getD #[])
        (atlasLevel4Rows[(atlasPackedChild row) % 7]?.getD #[]) row
theorem rawLevel3AllChecks_true : rawLevel3AllChecks = true := by decide +kernel
#print axioms rawLevel3AllChecks_true