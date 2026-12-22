import Order67TriangleFreeAtlasFiniteCheck
import Order67TriangleFreeAtlasEightLevel7
import Order67TriangleFreeAtlasEightLevel8
import Order67TriangleFreeAtlasEightInsert7
open Erdos151.Order67
def rawLevel7Chunk86Checks : Bool :=
  (List.range 5).all fun j =>
    (atlasLevel7Insertions[j + 86]?.getD #[]).all fun row =>
      atlasPackedNatIsoCheck 7 (atlasLevel7Rows[j + 86]?.getD #[])
        (atlasLevel8Rows[(atlasPackedChild row) % 410]?.getD #[]) row
theorem rawLevel7Chunk86Checks_true : rawLevel7Chunk86Checks = true := by decide +kernel
#print axioms rawLevel7Chunk86Checks_true