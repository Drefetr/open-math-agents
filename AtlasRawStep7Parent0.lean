import Order67TriangleFreeAtlasFiniteCheck
import Order67TriangleFreeAtlasEightLevel7
import Order67TriangleFreeAtlasEightLevel8
import Order67TriangleFreeAtlasEightInsert7
open Erdos151.Order67
def rawLevel7Parent0Checks : Bool :=
  (atlasLevel7Insertions[0]?.getD #[]).all fun row =>
    atlasPackedNatIsoCheck 7 (atlasLevel7Rows[0]?.getD #[])
      (atlasLevel8Rows[(atlasPackedChild row) % 410]?.getD #[]) row
theorem rawLevel7Parent0Checks_true : rawLevel7Parent0Checks = true := by decide +kernel
#print axioms rawLevel7Parent0Checks_true