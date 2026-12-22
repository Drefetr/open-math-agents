import Order67Generalisation12LabelledLuna
import Mathlib.Combinatorics.SimpleGraph.Clique

namespace Erdos151.Order67.Generalisation12.Luna

open Finset SimpleGraph
open scoped BigOperators Classical

/-- The retained vertices after deleting a root and all but an independent set of its
neighbors. -/
def rootDeletionVertices {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (I : Finset V) : Finset V :=
  I ∪ Gᶜ.neighborFinset v

/-- A safe set in the induced child can be enlarged by the deleted root. -/
theorem safe_root_insert_of_marked_independent_neighbors
    {V : Type*} [Fintype V] [DecidableEq V]
    (L : LabelledGraph V) [DecidableRel L.graph.Adj]
    [DecidableRel L.forbidden.Adj] (v : V) (I : Finset V)
    (hIneigh : I ⊆ L.graph.neighborFinset v)
    (hIind : L.graph.IsIndepSet (I : Set V))
    (hIrootMarked : ∀ x ∈ I, (markedGraph L).Adj v x)
    (T : Finset {x // x ∈ rootDeletionVertices L.graph v I})
    (hT : Safe (induceLabelled L (rootDeletionVertices L.graph v I)) T) :
    Safe L (insert v (T.map (Function.Embedding.subtype _)) : Finset V) := by
  classical
  let R := rootDeletionVertices L.graph v I
  let e : {x // x ∈ R} ↪ V := Function.Embedding.subtype _
  let B := T.map e
  have hBsafe : Safe L B := safe_induced_lift L R T hT
  have hBsub : ∀ x ∈ B, x ∈ R := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := mem_map.mp hx
    exact a.property
  have hRootAdj (x : V) (hx : x ∈ B) (hAdj : L.graph.Adj v x) : x ∈ I := by
    rcases mem_union.mp (hBsub x hx) with hxI | hxS
    · exact hxI
    · have hNot := (L.graph.compl_adj v x).mp
        ((L.graphᶜ.mem_neighborFinset v x).mp hxS)
      exact False.elim (hNot.2 hAdj)
  have hNoRootForbidden (x : V) (hx : x ∈ B) : ¬ L.forbidden.Adj v x := by
    intro hForbidden
    have hAdj : L.graph.Adj v x := L.forbidden_subgraph hForbidden
    have hxI := hRootAdj x hx hAdj
    exact (hIrootMarked x hxI).2 hForbidden
  have hNoRootTriangle (x y : V) (hx : x ∈ B) (hy : y ∈ B)
      (hxAdj : L.graph.Adj v x) (hyAdj : L.graph.Adj v y) : ¬ L.graph.Adj x y := by
    have hxI := hRootAdj x hx hxAdj
    have hyI := hRootAdj y hy hyAdj
    intro hxy
    exact hIind hxI hyI (by
      intro hEq
      subst y
      exact L.graph.irrefl hxy) hxy
  constructor
  · rintro a ha b hb c hc ⟨hab, hac, hbc⟩
    rcases mem_insert.mp ha with rfl | haB <;>
      rcases mem_insert.mp hb with rfl | hbB <;>
      rcases mem_insert.mp hc with rfl | hcB
    · exact L.graph.irrefl hab
    · exact L.graph.irrefl hab
    · exact L.graph.irrefl hac
    · exact hNoRootTriangle b c hbB hcB hab hac hbc
    · exact L.graph.irrefl hbc
    · exact hNoRootTriangle a c haB hcB hab.symm hbc hac
    · exact hNoRootTriangle a b haB hbB hac.symm hbc.symm hab
    · exact hBsafe.1 a haB b hbB c hcB ⟨hab, hac, hbc⟩
  · intro a ha b hb hForbidden
    rcases mem_insert.mp ha with rfl | haB <;>
      rcases mem_insert.mp hb with rfl | hbB
    · exact L.forbidden.irrefl hForbidden
    · exact hNoRootForbidden b hbB hForbidden
    · exact hNoRootForbidden a haB (L.forbidden.adj_symm hForbidden)
    · exact hBsafe.2 a haB b hbB hForbidden

/-- If the parent has safe cap `s`, the retained child has safe cap `s - 1`. -/
theorem root_deletion_child_safe_cap
    {V : Type*} [Fintype V] [DecidableEq V]
    (L : LabelledGraph V) [DecidableRel L.graph.Adj]
    [DecidableRel L.forbidden.Adj] (s : Nat)
    (hCap : ∀ A : Finset V, Safe L A → A.card ≤ s)
    (v : V) (I : Finset V)
    (hIneigh : I ⊆ L.graph.neighborFinset v)
    (hIind : L.graph.IsIndepSet (I : Set V))
    (hIrootMarked : ∀ x ∈ I, (markedGraph L).Adj v x) :
    ∀ T : Finset {x // x ∈ rootDeletionVertices L.graph v I},
      Safe (induceLabelled L (rootDeletionVertices L.graph v I)) T → T.card + 1 ≤ s := by
  classical
  intro T hT
  let R := rootDeletionVertices L.graph v I
  let e : {x // x ∈ R} ↪ V := Function.Embedding.subtype _
  let B := T.map e
  have hvNot : v ∉ B := by
    intro hv
    obtain ⟨x, hx, hEq⟩ := mem_map.mp hv
    have hVal : x.1 = v := hEq
    rcases mem_union.mp x.property with hxI | hxS
    · have hAdj := (L.graph.mem_neighborFinset v x.1).mp (hIneigh hxI)
      have hLoop : L.graph.Adj v v := by simpa only [hVal] using hAdj
      exact L.graph.irrefl hLoop
    · have hNe := (L.graph.compl_adj v x.1).mp
        ((L.graphᶜ.mem_neighborFinset v x.1).mp hxS)
      exact hNe.1 hVal.symm
  have hExtended := safe_root_insert_of_marked_independent_neighbors
    L v I hIneigh hIind hIrootMarked T hT
  have hCard := hCap (insert v B) hExtended
  rw [Finset.card_insert_of_notMem hvNot, card_map] at hCard
  simpa [B] using hCard

#print axioms safe_root_insert_of_marked_independent_neighbors
#print axioms root_deletion_child_safe_cap

end Erdos151.Order67.Generalisation12.Luna
