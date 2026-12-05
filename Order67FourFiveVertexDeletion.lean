import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Transfer a Ramsey density floor to vertex-deleted induced subgraphs. -/
namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
theorem four_five_degree_budget_of_deletion {n floor : Nat} {G : SimpleGraph (Fin (n + 1))}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (hFloor : ∀ (B : SimpleGraph (Fin n)) [DecidableRel B.Adj],
      B.CliqueFree 4 → Bᶜ.CliqueFree 5 → floor ≤ B.edgeFinset.card) (x : Fin (n + 1)) :
    floor + G.degree x ≤ G.edgeFinset.card := by
  let S := ({x} : Set (Fin (n + 1)))ᶜ
  have hSize : Fintype.card S = n := by
    dsimp [S]
    rw [Fintype.card_compl_set, @Fintype.card_unique ({x} : Set (Fin (n + 1))), Fintype.card_fin]
    omega
  let e : Fin n ≃ S := (Fintype.equivFinOfCardEq hSize).symm
  let f : Fin n ↪ Fin (n + 1) := e.toEmbedding.trans (Function.Embedding.subtype _)
  let B := (G.induce S).comap e
  have hB : B = G.comap f := rfl
  have hCl : B.CliqueFree 4 := hG.comap (hB.symm ▸ (SimpleGraph.Embedding.comap f G).isContained)
  have hComp : Bᶜ = Gᶜ.comap f := by
    ext i j
    change i ≠ j ∧ ¬ G.Adj (f i) (f j) ↔ f i ≠ f j ∧ ¬ G.Adj (f i) (f j)
    exact and_congr f.injective.ne_iff.symm Iff.rfl
  have hCo : Bᶜ.CliqueFree 5 := hGc.comap (hComp.symm ▸ (SimpleGraph.Embedding.comap f Gᶜ).isContained)
  have hEdge := (hFloor B hCl hCo).trans_eq (Iso.comap e (G.induce S)).card_edgeFinset_eq
  dsimp only [S] at hEdge
  rw [G.card_edgeFinset_induce_compl_singleton, G.card_edgeFinset_deleteIncidenceSet] at hEdge
  have hDeg := (card_le_card (G.incidenceFinset_subset x))
  rw [G.card_incidenceFinset_eq_degree x] at hDeg
  omega

end Erdos151.Order67
