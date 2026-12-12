import Order67ThirteenHighTwelvePositiveNineCoreExtension
import Order67ThirteenHighTwelveAfterIsolation

/-! Finite rows for the unmarked extension, with all marked rows zero. -/
namespace Erdos151.Order67.HighCut
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

theorem positive_marks_nine_core_actual_rows
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hH : H.card = 13) (h : AfterIsolation.Conclusion G H)
    (hM : (H.filter fun u => spokes G H u = 8).card ≤ 4) :
    let M := H.filter fun u => spokes G H u = 8
    ∃ (X : Finset (Fin 67)) (k : Fin 1897) (e : Fin 9 ↪ Fin 67)
      (f : Fin (4 - M.card) ↪ Fin 67)
      (rows : Fin (4 - M.card) → Finset (Fin 9))
      (edges : Fin (4 - M.card) → Fin (4 - M.card) → Bool),
      X ⊆ H \ M ∧ X.card = 9 ∧ univ.map e = X ∧
      (∀ i j, (atlasGraphAtNine k).Adj i j ↔ Bare G (e i) (e j)) ∧
      univ.map f = (H \ X) \ M ∧
      (∀ i j, j ∈ rows i ↔ Bare G (f i) (e j)) ∧
      (∀ i j, edges i j = true ↔ Bare G (f i) (f j)) ∧
      (∀ u ∈ M, ∀ v ∈ H, ¬ Bare G u v) := by
  intro M
  have hMH : M ⊆ H := filter_subset _ _
  have hIso : ∀ u ∈ M, ∀ v ∈ H, ¬ Bare G u v := by
    intro u hu v hv huv
    exact ((h.1 u (hMH hu) (mem_filter.mp hu).2).1 v hv) huv.1
  obtain ⟨X,k,e,f,hX,hCard,he,hAdj,hf,hIso⟩ :=
    positive_marks_nine_core_extension hH hMH hM hIso
  refine ⟨X,k,e,f,(fun i => univ.filter fun j => Bare G (f i) (e j)),
    (fun i j => decide (Bare G (f i) (f j))),hX,hCard,he,hAdj,hf,?_,?_,hIso⟩
  · intro i j
    simp
  · intro i j
    simp

#print axioms positive_marks_nine_core_actual_rows
end Erdos151.Order67.HighCut
