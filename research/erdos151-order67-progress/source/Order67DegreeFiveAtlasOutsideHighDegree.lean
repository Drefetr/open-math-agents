import Order67TriangleFreeAtlasEightBase
import Order67TriangleFreeAtlasEightLevel8

/-! Eight level-eight outside graphs have a vertex of degree at least six. -/

namespace Erdos151.Order67

open Finset SimpleGraph

/-- The level-eight atlas row decoded as a graph on the eight outside vertices. -/
def degreeFiveAtlasOutside (k : Fin 410) : SimpleGraph (Fin 8) :=
  atlasGraphOfRows (atlasLevel8Rows[k.val]?.getD #[])

instance (k : Fin 410) : DecidableRel (degreeFiveAtlasOutside k).Adj := by
  dsimp [degreeFiveAtlasOutside]
  infer_instance

/-- The first degree-obstructed atlas indices in this branch. -/
def degreeFiveHighDegreeAtlasIndices : Finset (Fin 410) :=
  {99, 335, 389, 390, 391, 392, 397, 407}

/-- Vertex seven is an explicit degree-six witness in each listed graph. -/
theorem degree_five_atlas_high_degree_witness {k : Fin 410}
    (hk : k ∈ degreeFiveHighDegreeAtlasIndices) :
    6 ≤ (univ.filter ((degreeFiveAtlasOutside k).Adj 7)).card := by
  simp only [degreeFiveHighDegreeAtlasIndices, mem_insert, mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- A graph with maximum degree five cannot be isomorphic to any of the
listed atlas graphs. This applies directly to the physical outside graph once
its degree bound has been established. -/
theorem degree_five_atlas_high_degree_not_iso
    (B : SimpleGraph (Fin 8)) [DecidableRel B.Adj]
    (hBound : ∀ v, (univ.filter (B.Adj v)).card ≤ 5)
    {k : Fin 410} (hk : k ∈ degreeFiveHighDegreeAtlasIndices) :
    ¬ Nonempty (B ≃g degreeFiveAtlasOutside k) := by
  classical
  rintro ⟨f⟩
  let x := f.symm 7
  have hMap : (univ.filter (B.Adj x)).map f.toEquiv.toEmbedding =
      univ.filter ((degreeFiveAtlasOutside k).Adj 7) := by
    ext z
    obtain ⟨y, rfl⟩ := f.toEquiv.surjective z
    simp only [mem_map, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨w, hw, heq⟩
      have hEq : w = y := f.toEquiv.injective heq
      subst w
      have hy := (f.map_rel_iff).mpr hw
      simpa [x] using hy
    · intro hy
      refine ⟨y, ?_, rfl⟩
      apply (f.map_rel_iff).mp
      simpa [x] using hy
  have hCard := congrArg Finset.card hMap
  rw [card_map] at hCard
  have hWitness := degree_five_atlas_high_degree_witness hk
  have hActual := hBound x
  omega

end Erdos151.Order67
