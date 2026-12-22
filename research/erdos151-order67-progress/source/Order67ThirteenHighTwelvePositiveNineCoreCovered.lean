import Order67ThirteenHighTwelvePositiveNineCoreRowConstraints

/-! Original positive-mark graph projected to the nine-core extension search. -/
namespace Erdos151.Order67.HighCut
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

theorem positive_marks_nine_core_covered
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
      (∀ u ∈ M, ∀ v ∈ H, ¬ Bare G u v) ∧
      (∀ i, AtlasIndependentMask (atlasGraphAtNine k) (rows i)) ∧
      (∀ i j, edges i j = true → Disjoint (rows i) (rows j)) ∧
      (∀ i j k, edges i j = true → edges j k = true → edges k i = true → False) := by
  intro M
  obtain ⟨X,k,e,f,rows,edges,hX,hCard,he,hCore,hf,hRows,hEdges,hIso⟩ :=
    positive_marks_nine_core_actual_rows hH h hM
  obtain ⟨hIndependent,hDisjoint,hTriangle⟩ := actual_extension_rows_triangle_free hCore hRows hEdges
  exact ⟨X,k,e,f,rows,edges,hX,hCard,he,hCore,hf,hRows,hEdges,hIso,
    hIndependent,hDisjoint,hTriangle⟩

#print axioms positive_marks_nine_core_covered
end Erdos151.Order67.HighCut
