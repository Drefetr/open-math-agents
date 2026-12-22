import Order67TriangleFreeAtlasFiniteCheck
import Order67TriangleFreeAtlasEightLevel7
import Order67TriangleFreeAtlasEightLevel8
import Order67TriangleFreeAtlasEightInsert7
open Erdos151.Order67
def rawLevel7Chunk10Checks : Bool :=
  (List.range 2).all fun j =>
    (atlasLevel7Insertions[j + 10]?.getD #[]).all fun row =>
      atlasPackedNatIsoCheck 7 (atlasLevel7Rows[j + 10]?.getD #[])
        (atlasLevel8Rows[(atlasPackedChild row) % 410]?.getD #[]) row
theorem rawLevel7Chunk10Checks_true : rawLevel7Chunk10Checks = true := by decide +kernel
#print axioms rawLevel7Chunk10Checks_true