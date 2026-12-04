import Order67TriangleFreeAtlasFiniteCheck
import Order67TriangleFreeAtlasEightLevel7
import Order67TriangleFreeAtlasEightLevel8
import Order67TriangleFreeAtlasEightInsert7
open Erdos151.Order67
def rawLevel7Chunk1Checks : Bool :=
  (List.range 1).all fun j =>
    (atlasLevel7Insertions[j + 1]?.getD #[]).all fun row =>
      atlasPackedNatIsoCheck 7 (atlasLevel7Rows[j + 1]?.getD #[])
        (atlasLevel8Rows[(atlasPackedChild row) % 410]?.getD #[]) row
theorem rawLevel7Chunk1Checks_true : rawLevel7Chunk1Checks = true := by decide +kernel
#print axioms rawLevel7Chunk1Checks_true