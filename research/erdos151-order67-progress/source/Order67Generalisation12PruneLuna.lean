import Order67Generalisation12LabelledLuna

namespace Erdos151.Order67.Generalisation12.Luna

open Finset SimpleGraph
open scoped Classical

/-- Remove marked edges without a triangle witness, while retaining all forbidden edges. -/
def pruneUnwitnessed {V : Type*} (L : LabelledGraph V) : LabelledGraph V where
  graph := {
    Adj x y := L.forbidden.Adj x y ∨
      (L.graph.Adj x y ∧ ∃ z, L.graph.Adj z x ∧ L.graph.Adj z y)
    symm.symm := by
      rintro x y (hForbidden | ⟨hxy, z, hzx, hzy⟩)
      · exact Or.inl hForbidden.symm
      · exact Or.inr ⟨hxy.symm, z, hzy, hzx⟩
    loopless.irrefl := by
      intro x hx
      rcases hx with hForbidden | ⟨h, _⟩
      · exact L.graph.irrefl (L.forbidden_subgraph hForbidden)
      · exact L.graph.irrefl h
  }
  forbidden := L.forbidden
  forbidden_subgraph := by
    intro x y h
    exact Or.inl h
  forbidden_no_triangle := by
    intro x y h z hz
    apply L.forbidden_no_triangle h z
    rcases hz with ⟨hzx, hzy⟩
    have hzxG : L.graph.Adj z x := by
      rcases hzx with hForbidden | ⟨h, _⟩
      · exact L.forbidden_subgraph hForbidden
      · exact h
    have hzyG : L.graph.Adj z y := by
      rcases hzy with hForbidden | ⟨h, _⟩
      · exact L.forbidden_subgraph hForbidden
      · exact h
    exact ⟨hzxG, hzyG⟩

/-- Pruning does not change which vertex sets are safe. -/
theorem safe_prune_iff {V : Type*} [DecidableEq V] (L : LabelledGraph V)
    [DecidableRel L.graph.Adj] [DecidableRel L.forbidden.Adj] (A : Finset V) :
    Safe (pruneUnwitnessed L) A ↔ Safe L A := by
  constructor
  · intro h
    constructor
    · intro a ha b hb c hc hTriangle
      apply h.1 a ha b hb c hc
      rcases hTriangle with ⟨hab, hac, hbc⟩
      refine ⟨?_, ?_, ?_⟩
      · exact Or.inr ⟨hab, c, hac.symm, hbc.symm⟩
      · exact Or.inr ⟨hac, b, hab.symm, hbc⟩
      · exact Or.inr ⟨hbc, a, hab, hac⟩
    · intro a ha b hb hForbidden
      exact h.2 a ha b hb hForbidden
  · intro h
    constructor
    · intro a ha b hb c hc hTriangle
      apply h.1 a ha b hb c hc
      rcases hTriangle with ⟨hab, hac, hbc⟩
      have hUnderlying (x y : V) :
          (pruneUnwitnessed L).graph.Adj x y → L.graph.Adj x y := by
        rintro (hForbidden | ⟨h, _⟩)
        · exact L.forbidden_subgraph hForbidden
        · exact h
      exact ⟨hUnderlying a b hab, hUnderlying a c hac, hUnderlying b c hbc⟩
    · intro a ha b hb hForbidden
      exact h.2 a ha b hb hForbidden

/-- The forbidden degrees are unchanged by pruning. -/
theorem forbidden_degree_prune_eq {V : Type*} [Fintype V] [DecidableEq V]
    (L : LabelledGraph V) [DecidableRel L.forbidden.Adj] (x : V) :
    (pruneUnwitnessed L).forbidden.degree x = L.forbidden.degree x := by
  have hN : (pruneUnwitnessed L).forbidden.neighborFinset x =
      L.forbidden.neighborFinset x := by
    ext y
    exact ((pruneUnwitnessed L).forbidden.mem_neighborFinset x y).trans
      (L.forbidden.mem_neighborFinset x y).symm
  calc
    (pruneUnwitnessed L).forbidden.degree x =
        ((pruneUnwitnessed L).forbidden.neighborFinset x).card := by
      rw [(pruneUnwitnessed L).forbidden.card_neighborFinset_eq_degree]
    _ = (L.forbidden.neighborFinset x).card := by rw [hN]
    _ = L.forbidden.degree x := by rw [L.forbidden.card_neighborFinset_eq_degree]

/-- Every marked edge left after pruning has a triangle witness in the pruned graph. -/
theorem marked_edges_pruned_witnessed {V : Type*} (L : LabelledGraph V)
    {x y : V} (h : (markedGraph (pruneUnwitnessed L)).Adj x y) :
    ∃ z, (pruneUnwitnessed L).graph.Adj z x ∧
      (pruneUnwitnessed L).graph.Adj z y := by
  rcases h with ⟨hAdj, hNotForbidden⟩
  rcases hAdj with hForbidden | ⟨hxy, z, hzx, hzy⟩
  · exact False.elim (hNotForbidden hForbidden)
  · refine ⟨z, ?_, ?_⟩
    · exact Or.inr ⟨hzx, y, hzy.symm, hxy.symm⟩
    · exact Or.inr ⟨hzy, x, hzx.symm, hxy⟩

#print axioms safe_prune_iff
#print axioms forbidden_degree_prune_eq
#print axioms marked_edges_pruned_witnessed

end Erdos151.Order67.Generalisation12.Luna
