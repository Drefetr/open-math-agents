import Order67TriangleFreeAtlasFiniteCheck
import Order67TriangleFreeAtlasEightLevel6
import Order67TriangleFreeAtlasEightLevel7
import Order67TriangleFreeAtlasEightInsert6
open Erdos151.Order67
def rawLevel6Chunk8Checks : Bool :=
  (List.range 3).all fun j =>
    (atlasLevel6Insertions[j + 8]?.getD #[]).all fun row =>
      atlasPackedNatIsoCheck 6 (atlasLevel6Rows[j + 8]?.getD #[])
        (atlasLevel7Rows[(atlasPackedChild row) % 107]?.getD #[]) row
theorem rawLevel6Chunk8Checks_true : rawLevel6Chunk8Checks = true := by decide +kernel
#print axioms rawLevel6Chunk8Checks_true