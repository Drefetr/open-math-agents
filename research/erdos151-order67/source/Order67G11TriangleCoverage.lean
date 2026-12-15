import Order67Generalisation11ElementaryTriangleFloors

/-! Transfer elementary triangle-free comparison bounds through a finite indexing. -/

namespace Erdos151.Order67.G11
open Finset SimpleGraph TriangleFloor
open scoped Classical

theorem triangle_covered {s : Nat} (hs : s ≤ 13) :
    Scalar.Covers (Feasible s) (triangleRow s) := all_triangle_ranks hs

theorem triangle_graph_bound {n s : Nat} (hs : s ≤ 13) (G : SimpleGraph (Fin n))
    (ht : G.CliqueFree 3)
    (hc : ∀ T : Finset (Fin n), G.IsIndepSet T → T.card ≤ s) :
    ∃ t, (triangleRow s)[n]? = some t ∧ t ≤ G.edgeFinset.card :=
  triangle_covered hs (show Feasible s n _ from ⟨G, ht, hc, rfl⟩)

/-- Edge cardinality and independence transfer through a finite indexing. -/
theorem triangle_finite_bound {V : Type*} [Fintype V] [DecidableEq V]
    {s : Nat} (hs : s ≤ 13) (G : SimpleGraph V) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hc : ∀ T : Finset V, G.IsIndepSet T → T.card ≤ s) :
    ∃ t, (triangleRow s)[Fintype.card V]? = some t ∧ t ≤ G.edgeFinset.card := by
  let e := (Fintype.equivFin V).symm
  let J := G.comap e
  let : DecidableRel J.Adj := fun a b => Classical.propDecidable (J.Adj a b)
  let i : J ≃g G := SimpleGraph.Iso.comap e G
  have hJ : J.CliqueFree 3 := ht.comap i.toCopy.isContained
  have hi (T : Finset (Fin (Fintype.card V))) (hind : J.IsIndepSet T) : T.card ≤ s := by
    have hmap : G.IsIndepSet (T.map e.toEmbedding) := by
      intro a ha b hb hab h
      obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hb
      exact hind hx hy (fun hxy => hab (congrArg e hxy)) h
    simpa using hc _ hmap
  obtain ⟨t,hr,he⟩ := triangle_graph_bound hs J hJ hi
  exact ⟨t,hr,he.trans_eq i.card_edgeFinset_eq⟩

#print axioms triangle_finite_bound
#print axioms triangle_covered
#print axioms triangle_graph_bound

end Erdos151.Order67.G11
