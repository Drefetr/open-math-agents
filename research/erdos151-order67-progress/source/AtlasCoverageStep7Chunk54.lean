import Order67TriangleFreeAtlasFiniteCheck
import Order67TriangleFreeAtlasEightLevel7
import Order67TriangleFreeAtlasEightInsert7
open Erdos151.Order67
def rawCoverageStep7Chunk54 : Bool :=
  (List.range 4).all fun j =>
    atlasParentRangeCoverageCheck (atlasGraphOfRows (n := 7) (atlasLevel7Rows[j + 54]?.getD #[]))
      ((atlasLevel7Insertions[j + 54]?.getD #[]).toList.map (atlasPackedMaskSet 7))
theorem rawCoverageStep7Chunk54_true : rawCoverageStep7Chunk54 = true := by decide +kernel
#print axioms rawCoverageStep7Chunk54_true