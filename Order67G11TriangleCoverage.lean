import Order67G11TriangleValues
import Order67Generalisation11ElementaryTriangleFloors

/-! Expose all verified triangle-free comparison rows for the two-colour argument.
The original coverage theorem exports only ranks 11, 12 and 13. The private
one-step proof below is adapted from its physical row construction. -/

namespace Erdos151.Order67.G11
open Finset SimpleGraph TriangleFloor
open scoped Classical

private theorem zero_covers : Scalar.Covers (Feasible 0) [0] := by
  intro n E h
  obtain ⟨G,_,hs,_⟩ := h
  have he : n=0 := by
    by_contra! hp
    let v : Fin n := ⟨0,by omega⟩
    have hi : G.IsIndepSet (↑({v} : Finset (Fin n)) : Set (Fin n)) := by simp
    have h := hs _ hi
    simp at h
  subst n
  exact ⟨0,rfl,Nat.zero_le _⟩

private theorem physical_row (s : Nat) (prev : List Nat) (old : Scalar.Covers (Feasible s) prev) :
    RowInputs (Feasible (s+1)) (s+1) prev := by
  constructor
  · intro n E m h hm
    obtain ⟨G,hG,hc,_⟩ := h
    let e : Fin m ↪ Fin n := Fin.castLEEmb hm
    refine ⟨_,G.comap e,hG.comap (Embedding.comap e G).isContained,?_,rfl⟩
    intro T hT
    have hi : G.IsIndepSet (↑(T.map e) : Set (Fin n)) := by
      intro a ha b hb hne hadj
      obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
      exact hT hi hj (fun eq => hne (congrArg e eq)) hadj
    simpa using hc (T.map e) hi
  · intro n E h
    obtain ⟨G,hG,hc,rfl⟩ := h
    have hSum := sum_le_sum (s:=univ) (g:=fun _ : Fin n => s+1)
      (fun v _ => (degree_bounds G hG hc v).trans (min_le_left _ _))
    simpa only [G.sum_degrees_eq_twice_card_edges,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using hSum
  · intro n E hn h
    obtain ⟨G,hG,hc,_⟩ := h
    let v : Fin n := ⟨0,hn⟩
    obtain ⟨_,hF,_⟩ := physical_degree_deletion G hG hc v
    obtain ⟨f,hf,_⟩ := old hF
    exact has_pair_of_degree (degree_bounds G hG hc v) hf
  · intro n E r _ h hall
    obtain ⟨G,hG,hc,rfl⟩ := h
    apply Generalisation10.simple_graph_scalar_sum
    intro v
    obtain ⟨e,hF,heq⟩ := physical_degree_deletion G hG hc v
    obtain ⟨f,hf,hfe⟩ := old hF
    have hnum := degree_inequality hall (degree_bounds G hG hc v) hf
    omega

/-- Coverage at every cap through thirteen, including the initial cap zero. -/
theorem triangle_covered {s : Nat} (hs : s ≤ 13) :
    Scalar.Covers (Feasible s) (triangleRow s) := by
  have h1 : Scalar.Covers (Feasible 1) floors1 := rank_covers (physical_row 0 [0] zero_covers) rank_1_verified
  have h2 : Scalar.Covers (Feasible 2) floors2 := rank_covers (physical_row 1 floors1 h1) rank_2_verified
  have h3 : Scalar.Covers (Feasible 3) floors3 := rank_covers (physical_row 2 floors2 h2) rank_3_verified
  have h4 : Scalar.Covers (Feasible 4) floors4 := rank_covers (physical_row 3 floors3 h3) rank_4_verified
  have h5 : Scalar.Covers (Feasible 5) floors5 := rank_covers (physical_row 4 floors4 h4) rank_5_verified
  have h6 : Scalar.Covers (Feasible 6) floors6 := rank_covers (physical_row 5 floors5 h5) rank_6_verified
  have h7 : Scalar.Covers (Feasible 7) floors7 := rank_covers (physical_row 6 floors6 h6) rank_7_verified
  have h8 : Scalar.Covers (Feasible 8) floors8 := rank_covers (physical_row 7 floors7 h7) rank_8_verified
  have h9 : Scalar.Covers (Feasible 9) floors9 := rank_covers (physical_row 8 floors8 h8) rank_9_verified
  have h10 : Scalar.Covers (Feasible 10) floors10 := rank_covers (physical_row 9 floors9 h9) rank_10_verified
  interval_cases s <;> intro n E h
  · exact zero_covers h
  · exact h1 h
  · exact h2 h
  · exact h3 h
  · exact h4 h
  · exact h5 h
  · exact h6 h
  · exact h7 h
  · exact h8 h
  · exact h9 h
  · exact h10 h
  · exact elementary_triangle_floors.1 h
  · exact elementary_triangle_floors.2.1 h
  · exact elementary_triangle_floors.2.2 h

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
