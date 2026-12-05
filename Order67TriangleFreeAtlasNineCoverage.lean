import Order67TriangleFreeAtlasNineMinRoot
import Order67TriangleFreeAtlasEightComplete

namespace Erdos151.Order67

open Finset SimpleGraph

theorem atlasNineCoverage_of_parent_covers (hInsert : ∀ p : Fin 410, AtlasNineMinimumParentCover p.val)
    (G : SimpleGraph (Fin 9)) (hG : AtlasTriangleFree G) :
    ∃ i : Fin 1897, Nonempty (G ≃g atlasGraphAtNine i) := by
  have hCover : ∀ R, R ∈ atlasEightReps8 → ∀ mask, AtlasIndependentMask R mask →
      AtlasLastMinimumDegree (insertLastGraph R mask) →
      ∃ Q, Q ∈ atlasNineReps ∧ Nonempty (insertLastGraph R mask ≃g Q) := by
    intro R hR mask hMask hMin
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hR
    exact hInsert p mask hMask hMin
  obtain ⟨R, hR, hIso⟩ := triangle_free_atlas_coverage_step_of_minimum_degree atlasEightReps8 atlasNineReps
    atlasEightCover8 hCover G hG
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hR
  exact ⟨i, by simpa [atlasGraphAtNine] using hIso⟩

#print axioms atlasNineCoverage_of_parent_covers

end Erdos151.Order67
