import Order67Generalisation12Ceiling
import Order67Generalisation12RawPhysical
import Order67Generalisation12ElementaryChildFloorLuna

/-! Transfer a weighted bound at a fixed order to arbitrary larger labelled
children, with the same high count and forbidden degree caps. -/

namespace Erdos151.Order67.Generalisation12.Luna
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
    (L : LabelledGraph V) [DecidableRel L.graph.Adj] [DecidableRel L.forbidden.Adj]

theorem scaledPotential_split (q u : Nat) :
    scaledPotential q u L =
      ((q : Int) - u) * L.graph.edgeFinset.card + (u : Int) * L.forbidden.edgeFinset.card := by
  unfold scaledPotential
  rw [graph_edges_eq_forbidden_add_marked L]
  push_cast
  ring

theorem scaledPotential_nonneg_100 {u : Nat} (hu : u ≤ 100) :
    0 ≤ scaledPotential 100 u L := by
  rw [scaledPotential_split]
  exact add_nonneg (mul_nonneg (by omega) (by positivity)) (by positivity)

omit [DecidableEq V] in
private theorem edge_count_le_embedding {W : Type*} [Fintype W]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : SimpleGraph W) [DecidableRel J.Adj] (e : W ↪ V)
    (lift : ∀ x y, J.Adj x y → G.Adj (e x) (e y)) :
    J.edgeFinset.card ≤ G.edgeFinset.card := by
  have sub : J.edgeFinset.map e.sym2Map ⊆ G.edgeFinset := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hz
    induction a using Sym2.inductionOn with
    | _ x y =>
      exact mem_edgeFinset.mpr (lift x y (mem_edgeFinset.mp ha))
  simpa only [card_map] using card_le_card sub

/-- Monotonicity requires both underlying and forbidden edge inclusions. -/
theorem scaledPotential_embedding_le {W : Type*} [Fintype W] [DecidableEq W]
    (J : LabelledGraph W) [DecidableRel J.graph.Adj] [DecidableRel J.forbidden.Adj]
    (e : W ↪ V) {q u : Nat} (hu : u ≤ q)
    (hg : ∀ x y, J.graph.Adj x y → L.graph.Adj (e x) (e y))
    (hf : ∀ x y, J.forbidden.Adj x y → L.forbidden.Adj (e x) (e y)) :
    scaledPotential q u J ≤ scaledPotential q u L := by
  have hG := edge_count_le_embedding L.graph J.graph e hg
  have hF := edge_count_le_embedding L.forbidden J.forbidden e hf
  rw [scaledPotential_split,scaledPotential_split]
  exact add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast hG) (by omega))
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hF) (by positivity))

/-- Pass to exactly n vertices, prune, and apply the ordinary row. Pruning
makes the bare edges exactly the restrictions of the inherited forbidden edges. -/
theorem weighted_of_original_caps {s n H D u : Nat} {r : Int}
    (h4 : L.graph.CliqueFree 4) (cap : ∀ T, Safe L T → T.card ≤ s)
    (hH : highCount L ≤ H) (hD : ∀ v, L.forbidden.degree v ≤ D)
    (hn : n ≤ Fintype.card V) (hu : u ≤ 100)
    (row : ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
      (∀ T, Erdos151.Order67.Safe G T → T.card ≤ s) →
      Erdos151.Order67.highCount G ≤ H → (∀ v, bareDegree G v ≤ D) →
      r ≤ scaledPotential 100 u (labelOriginal G)) :
    r ≤ scaledPotential 100 u L := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card V by simpa using hn)
  let R := restrictFin L e
  let G := (pruneUnwitnessed R).graph
  have hg (x y : Fin n) (h : G.Adj x y) : L.graph.Adj (e x) (e y) := by
    rcases h with hf | ⟨h,_⟩
    · exact R.forbidden_subgraph hf
    · exact h
  have hf (x y : Fin n) (h : Bare G x y) : L.forbidden.Adj (e x) (e y) :=
    (pruned_forbidden_iff_bare R x y).mpr h
  have hd (v : Fin n) : bareDegree G v ≤ L.forbidden.degree (e v) :=
    bareDegree_pruned_restrictFin_le L e v
  refine le_trans (row G ?_ ?_ ?_ (fun v => (hd v).trans (hD (e v))))
    (scaledPotential_embedding_le L (labelOriginal G) e hu hg hf)
  · exact h4.comap (SimpleGraph.isContained_iff_exists_le_comap.mpr
      ⟨e,fun x y h => hg x y h⟩)
  · intro T h
    have hmap := safe_restrictFin_map L e T ((pruned_ordinary_safe_iff R T).mp h)
    simpa using cap _ hmap
  · let B := univ.filter fun v => 6 ≤ bareDegree G v
    have hsub : B.map e ⊆ highVertices L := by
      intro y hy
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
      exact mem_filter.mpr ⟨mem_univ _, le_trans (mem_filter.mp hv).2 (hd v)⟩
    have hcard := card_le_card hsub
    rw [card_map] at hcard
    exact le_trans hcard hH

theorem weighted_of_original {V : Type} [Fintype V] [DecidableEq V]
    (L : LabelledGraph V) [DecidableRel L.graph.Adj] [DecidableRel L.forbidden.Adj]
    {s n u : Nat} {r : Int} (cls : ChildClass L s)
    (hn : n ≤ Fintype.card V) (hu : u ≤ 100)
    (row : ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
      (∀ T, Erdos151.Order67.Safe G T → T.card ≤ s) →
      Erdos151.Order67.highCount G ≤ 13 → (∀ v, bareDegree G v ≤ 10) →
      r ≤ scaledPotential 100 u (labelOriginal G)) :
    r ≤ scaledPotential 100 u L :=
  weighted_of_original_caps L cls.1 cls.2.1 cls.2.2.1 cls.2.2.2 hn hu row

#print axioms scaledPotential_split
#print axioms scaledPotential_nonneg_100
#print axioms scaledPotential_embedding_le
#print axioms weighted_of_original_caps
#print axioms weighted_of_original
end Erdos151.Order67.Generalisation12.Luna
