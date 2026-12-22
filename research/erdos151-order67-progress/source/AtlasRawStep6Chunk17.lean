import Order67TriangleFreeAtlasFiniteCheck
import Order67TriangleFreeAtlasEightLevel6
import Order67TriangleFreeAtlasEightLevel7
import Order67TriangleFreeAtlasEightInsert6
open Erdos151.Order67
def rawLevel6Chunk17Checks : Bool :=
  (List.range 3).all fun j =>
    (atlasLevel6Insertions[j + 17]?.getD #[]).all fun row =>
      atlasPackedNatIsoCheck 6 (atlasLevel6Rows[j + 17]?.getD #[])
        (atlasLevel7Rows[(atlasPackedChild row) % 107]?.getD #[]) row
theorem rawLevel6Chunk17Checks_true : rawLevel6Chunk17Checks = true := by decide +kernel
#print axioms rawLevel6Chunk17Checks_true