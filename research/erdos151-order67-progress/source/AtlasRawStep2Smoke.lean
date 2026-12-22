import Order67TriangleFreeAtlasFiniteCheck
import Order67TriangleFreeAtlasEightLevel2
import Order67TriangleFreeAtlasEightLevel3
import Order67TriangleFreeAtlasEightInsert2
open Erdos151.Order67
def rawLevel2ParentChecks : Bool :=
  (List.finRange 2).all fun p =>
    (atlasLevel2Insertions[p.val]?.getD #[]).all fun row =>
      atlasPackedNatIsoCheck 2 (atlasLevel2Rows[p.val]?.getD #[])
        (atlasLevel3Rows[(atlasPackedChild row) % 3]?.getD #[]) row
#eval rawLevel2ParentChecks
theorem rawLevel2ParentChecks_true : rawLevel2ParentChecks = true := by decide +kernel
#print axioms rawLevel2ParentChecks_true