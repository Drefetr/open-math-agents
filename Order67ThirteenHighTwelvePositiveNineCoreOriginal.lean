import Order67HighCutProjection
import Order67TriangleFreeAtlasNineComplete

/-! Every positive-mark high graph has a physical nine-vertex atlas core. -/
namespace Erdos151.Order67.HighCut
open Finset SimpleGraph
open scoped Classical

theorem positive_marks_nine_core_original
    {G : SimpleGraph (Fin 67)} {H M : Finset (Fin 67)}
    (hH : H.card = 13) (hMH : M ⊆ H) (hM : M.card ≤ 4) :
    ∃ (X : Finset (Fin 67)) (k : Fin 1897) (e : Fin 9 ↪ Fin 67),
      X ⊆ H \ M ∧ X.card = 9 ∧ (H \ X).card = 4 ∧ M ⊆ H \ X ∧
      univ.map e = X ∧ ∀ i j, (atlasGraphAtNine k).Adj i j ↔ Bare G (e i) (e j) := by
  have hEnough : 9 ≤ (H \ M).card := by
    rw [card_sdiff_of_subset hMH, hH]
    omega
  obtain ⟨X,hX,hCard⟩ := exists_subset_card_eq hEnough
  have hXH : X ⊆ H := fun _ hx => (mem_sdiff.mp (hX hx)).1
  have hRemain : (H \ X).card = 4 := by
    rw [card_sdiff_of_subset hXH,hH,hCard]
  have hMarks : M ⊆ H \ X := by
    intro x hx
    refine mem_sdiff.mpr ⟨hMH hx,?_⟩
    intro hxX
    exact (mem_sdiff.mp (hX hxX)).2 hx
  obtain ⟨k,e,he,hAdj⟩ := label_bare_cut hCard atlasGraphAtNine
    every_triangle_free_fin9_is_atlas_representative
  exact ⟨X,k,e,hX,hCard,hRemain,hMarks,he,hAdj⟩

#print axioms positive_marks_nine_core_original
end Erdos151.Order67.HighCut
