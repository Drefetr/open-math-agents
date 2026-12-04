import Order67TriangleFreeAtlasFiniteCheck
import Order67TriangleFreeAtlasEightLevel7
import Order67TriangleFreeAtlasEightInsert7
open Erdos151.Order67
def rawLevel7Parents01Coverage : Bool :=
  (List.range 2).all fun j =>
    atlasParentRangeCoverageCheck (atlasGraphOfRows (n := 7) (atlasLevel7Rows[j]?.getD #[]))
      ((atlasLevel7Insertions[j]?.getD #[]).toList.map (atlasPackedMaskSet 7))
theorem rawLevel7Parents01Coverage_true : rawLevel7Parents01Coverage = true := by decide +kernel
#print axioms rawLevel7Parents01Coverage_true