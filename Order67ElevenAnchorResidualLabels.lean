import Order67ElevenAnchorResidualDensity

/-! Relabel the physical residual graph for finite adjacency checks. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
/-- A labeling of the physical residue preserves its four-clique and
independence restrictions. -/
theorem eleven_anchor_labeled_residue_restrictions
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {z : Nat}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (f : Fin z ≃ (residue (G := G) I : Set (Fin 67))) :
    let j := f.toEmbedding.trans (Function.Embedding.subtype _)
    let B := G.comap j
    B.CliqueFree 4 ∧ ∀ S : Finset (Fin z), B.IsIndepSet S → S.card ≤ 2 := by
  let j : Fin z ↪ Fin 67 := f.toEmbedding.trans (Function.Embedding.subtype _)
  let B := G.comap j
  let E : B ↪g G := SimpleGraph.Embedding.comap j G
  refine ⟨hG.comap E.isContained, ?_⟩
  intro S hS
  have hMap : G.IsIndepSet (S.map j) := by
    intro x hx y hy hne hxy
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
    exact hS hu hv (fun h => hne (congrArg j h)) (E.map_rel_iff.mp hxy)
  have hSub : S.map j ⊆ residue (G := G) I := by
    intro x hx
    obtain ⟨u, _, rfl⟩ := mem_map.mp hx
    exact (f u).property
  have h := eleven_anchor_residue_independent_bound hNo14 hI hSize hSub hMap
  simpa using h

open Classical in
/-- Relabeling does not change the number of residual edges. -/
theorem eleven_anchor_labeled_residue_edges
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {z : Nat}
    (f : Fin z ≃ (residue (G := G) I : Set (Fin 67))) :
    let j := f.toEmbedding.trans (Function.Embedding.subtype _)
    (G.comap j).edgeFinset.card =
      (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card := by
  let j : Fin z ↪ Fin 67 := f.toEmbedding.trans (Function.Embedding.subtype _)
  let B := G.comap j
  let C := G.induce (residue (G := G) I : Set (Fin 67))
  let iso : B ≃g C := ⟨f, Iff.rfl⟩
  exact iso.card_edgeFinset_eq

open Classical in
/-- The residual vertices with a single ordinary anchor form a clique. -/
theorem eleven_anchor_unique_is_clique
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hLocal : OrdinaryLocal G I) {a : Fin 67} (ha : a ∈ I) :
    G.IsClique (ordinaryUnique (G := G) I (residue (G := G) I) a) := by
  have hPrivate {x : Fin 67}
      (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) :
      OrdinaryPrivateAt G I a x := by
    have heq := (mem_filter.mp hx).2
    have haN : a ∈ ordinaryNeighbors (G := G) I x := by rw [heq]; simp
    refine ⟨(mem_residue.mp (mem_filter.mp hx).1).1, (mem_ordinaryNeighbors.mp haN).2, ?_⟩
    intro b hb hne hadj
    have hbN : b ∈ ordinaryNeighbors (G := G) I x := mem_ordinaryNeighbors.mpr ⟨hb, hadj⟩
    exact hne (by simpa only [heq, mem_singleton] using hbN)
  intro x hx y hy hne
  exact hLocal.2 a ha x y (hPrivate hx) (hPrivate hy) hne

end Erdos151.Order67
