import Order67TriangleFreeAtlasFiniteCheck
import Order67TriangleFreeAtlasEightLevel7
import Order67TriangleFreeAtlasEightInsert7
open Erdos151.Order67
def rawCoverageStep7Chunk102 : Bool :=
  (List.range 5).all fun j =>
    atlasParentRangeCoverageCheck (atlasGraphOfRows (n := 7) (atlasLevel7Rows[j + 102]?.getD #[]))
      ((atlasLevel7Insertions[j + 102]?.getD #[]).toList.map (atlasPackedMaskSet 7))
theorem rawCoverageStep7Chunk102_true : rawCoverageStep7Chunk102 = true := by decide +kernel
#print axioms rawCoverageStep7Chunk102_true