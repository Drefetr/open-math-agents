import Order67TriangleFreeAtlasFiniteCheck
import Order67TriangleFreeAtlasEightLevel7
import Order67TriangleFreeAtlasEightLevel8
import Order67TriangleFreeAtlasEightInsert7
open Erdos151.Order67
def rawLevel7Chunk58Checks : Bool :=
  (List.range 4).all fun j =>
    (atlasLevel7Insertions[j + 58]?.getD #[]).all fun row =>
      atlasPackedNatIsoCheck 7 (atlasLevel7Rows[j + 58]?.getD #[])
        (atlasLevel8Rows[(atlasPackedChild row) % 410]?.getD #[]) row
theorem rawLevel7Chunk58Checks_true : rawLevel7Chunk58Checks = true := by decide +kernel
#print axioms rawLevel7Chunk58Checks_true