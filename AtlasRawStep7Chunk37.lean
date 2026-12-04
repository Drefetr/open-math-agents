import Order67TriangleFreeAtlasFiniteCheck
import Order67TriangleFreeAtlasEightLevel7
import Order67TriangleFreeAtlasEightLevel8
import Order67TriangleFreeAtlasEightInsert7
open Erdos151.Order67
def rawLevel7Chunk37Checks : Bool :=
  (List.range 4).all fun j =>
    (atlasLevel7Insertions[j + 37]?.getD #[]).all fun row =>
      atlasPackedNatIsoCheck 7 (atlasLevel7Rows[j + 37]?.getD #[])
        (atlasLevel8Rows[(atlasPackedChild row) % 410]?.getD #[]) row
theorem rawLevel7Chunk37Checks_true : rawLevel7Chunk37Checks = true := by decide +kernel
#print axioms rawLevel7Chunk37Checks_true