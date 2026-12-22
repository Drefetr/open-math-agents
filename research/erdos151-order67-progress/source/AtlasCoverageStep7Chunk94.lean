import Order67TriangleFreeAtlasFiniteCheck
import Order67TriangleFreeAtlasEightLevel7
import Order67TriangleFreeAtlasEightInsert7
open Erdos151.Order67
def rawCoverageStep7Chunk94 : Bool :=
  (List.range 4).all fun j =>
    atlasParentRangeCoverageCheck (atlasGraphOfRows (n := 7) (atlasLevel7Rows[j + 94]?.getD #[]))
      ((atlasLevel7Insertions[j + 94]?.getD #[]).toList.map (atlasPackedMaskSet 7))
theorem rawCoverageStep7Chunk94_true : rawCoverageStep7Chunk94 = true := by decide +kernel
#print axioms rawCoverageStep7Chunk94_true