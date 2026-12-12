import Order67ThirteenHighTwelvePositiveNineCoreOriginal

/-! The remaining unmarked highs retain all their actual extension edges. -/
namespace Erdos151.Order67.HighCut
open Finset SimpleGraph
open scoped Classical

theorem positive_marks_nine_core_extension
    {G : SimpleGraph (Fin 67)} {H M : Finset (Fin 67)}
    (hH : H.card = 13) (hMH : M ⊆ H) (hM : M.card ≤ 4)
    (hIso : ∀ u ∈ M, ∀ v ∈ H, ¬ Bare G u v) :
    ∃ (X : Finset (Fin 67)) (k : Fin 1897) (e : Fin 9 ↪ Fin 67)
      (f : Fin (4 - M.card) ↪ Fin 67),
      X ⊆ H \ M ∧ X.card = 9 ∧ univ.map e = X ∧
      (∀ i j, (atlasGraphAtNine k).Adj i j ↔ Bare G (e i) (e j)) ∧
      univ.map f = (H \ X) \ M ∧
      (∀ u ∈ M, ∀ v ∈ H, ¬ Bare G u v) := by
  obtain ⟨X,k,e,hX,hCard,hRemain,hMarks,he,hAdj⟩ :=
    positive_marks_nine_core_original hH hMH hM
  let Q := (H \ X) \ M
  have hQ : Q.card = 4 - M.card := by
    dsimp [Q]
    rw [card_sdiff_of_subset hMarks,hRemain]
  let q : Fin (4 - M.card) ≃ Q := (Finset.equivFinOfCardEq hQ).symm
  let f : Fin (4 - M.card) ↪ Fin 67 :=
    q.toEmbedding.trans (Function.Embedding.subtype (· ∈ Q))
  have hf : univ.map f = Q := by
    ext v
    constructor
    · intro hv
      obtain ⟨i,_,rfl⟩ := mem_map.mp hv
      exact (q i).property
    · intro hv
      refine mem_map.mpr ⟨q.symm ⟨v,hv⟩,mem_univ _,?_⟩
      change (q (q.symm ⟨v,hv⟩)).val = v
      rw [Equiv.apply_symm_apply]
  exact ⟨X,k,e,f,hX,hCard,he,hAdj,hf,hIso⟩

#print axioms positive_marks_nine_core_extension
end Erdos151.Order67.HighCut
