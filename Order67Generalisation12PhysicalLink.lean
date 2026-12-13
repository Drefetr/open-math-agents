import Order67Generalisation12LinkChoice
import Order67Generalisation13LabelledChildBudget

/-! The auxiliary link uses exactly the marked neighbours of the original vertex. -/
namespace Erdos151.Order67.Generalisation12.Luna
open Finset SimpleGraph LinkBounds
open scoped Classical

theorem actual_marked_link {V : Type*} [Fintype V] [DecidableEq V] (L : LabelledGraph V)
    [DecidableRel L.graph.Adj] [DecidableRel L.forbidden.Adj] (v : V) (h4 : L.graph.CliqueFree 4) :
    ∃ e : Fin (markedDegree L v) ↪ V, (∀ z, (markedGraph L).Adj v z ↔ ∃ i, e i=z) ∧
      (L.graph.comap e).CliqueFree 3 := by
  classical
  let M := (L.graph.neighborFinset v).filter fun y => ¬ L.forbidden.Adj v y
  let idx : M ≃ Fin (markedDegree L v) := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; rfl)
  let e := idx.symm.toEmbedding.trans (Function.Embedding.subtype (fun x => x∈M))
  have row (z : V) : (markedGraph L).Adj v z ↔ z∈M := by
    simp [M,markedGraph]
  refine ⟨e,fun z => (row z).trans ?_,?_⟩
  · constructor
    · intro hz
      exact ⟨idx ⟨z,hz⟩,by simp [e]⟩
    · rintro ⟨i,rfl⟩
      exact (idx.symm i).property
  · have hw : L.graph.CliqueFreeOn Set.univ 4 := h4.cliqueFreeOn
    have hn : L.graph.CliqueFreeOn (L.graph.neighborSet v) 3 := by
      simpa using SimpleGraph.CliqueFreeOn.of_succ L.graph (n:=3) hw (Set.mem_univ v)
    have hm : L.graph.CliqueFreeOn (M : Set V) 3 := by
      intro t sub
      exact hn (fun z hz => ((row z).mpr (sub hz)).1)
    have ht := (L.graph.cliqueFree_induce_iff _ _).mpr hm
    exact ht.comap (SimpleGraph.Iso.comap idx.symm (L.graph.induce (M : Set V))).toCopy.isContained

#print axioms actual_marked_link
end Erdos151.Order67.Generalisation12.Luna
