import Order67TriangleFreeAtlasFiniteCheck
import Order67TriangleFreeAtlasEightLevel5
import Order67TriangleFreeAtlasEightLevel6
import Order67TriangleFreeAtlasEightInsert5
open Erdos151.Order67
def rawLevel5AllChecks : Bool :=
  (List.finRange 14).all fun p =>
    (atlasLevel5Insertions[p.val]?.getD #[]).all fun row =>
      atlasPackedNatIsoCheck 5 (atlasLevel5Rows[p.val]?.getD #[])
        (atlasLevel6Rows[(atlasPackedChild row) % 38]?.getD #[]) row
theorem rawLevel5AllChecks_true : rawLevel5AllChecks = true := by decide +kernel
#print axioms rawLevel5AllChecks_true