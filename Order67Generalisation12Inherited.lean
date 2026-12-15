import Order67Generalisation12ElementaryChildFloorLuna
import Order67Generalisation12PruneLuna

/-! Transfer of weighted bounds and forbidden-degree budgets through labelled recursion. -/

namespace Erdos151.Order67.Generalisation12.Luna

open Finset SimpleGraph
open scoped BigOperators Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
  (L : LabelledGraph V) [DecidableRel L.graph.Adj] [DecidableRel L.forbidden.Adj]

theorem prune_graph_le : (pruneUnwitnessed L).graph ≤ L.graph := by
  rintro x y (hf | ⟨h, _⟩)
  · exact L.forbidden_subgraph hf
  · exact h

theorem highCount_prune_eq : highCount (pruneUnwitnessed L) = highCount L := by
  unfold highCount highVertices
  simp only [forbidden_degree_prune_eq L]

theorem forbidden_degree_cap_induce (A : Finset V) {d : Nat}
    (hD : ∀ v, L.forbidden.degree v ≤ d) (x : {v // v ∈ A}) :
    (induceLabelled L A).forbidden.degree x ≤ d :=
  (forbidden_degree_le_of_induce L A x).trans (hD x.val)

/-- Every pruned edge removes exactly the marked-edge weight from the potential. -/
theorem scaledPotential_prune_gap (q p : Nat) :
    scaledPotential q p L - scaledPotential q p (pruneUnwitnessed L) =
      ((q : Int) - p) * ((L.graph.edgeFinset.card : Int) -
        (pruneUnwitnessed L).graph.edgeFinset.card) := by
  have hf : (pruneUnwitnessed L).forbidden.edgeFinset = L.forbidden.edgeFinset := by
    ext e
    simp only [SimpleGraph.mem_edgeFinset]
    rfl
  unfold scaledPotential
  rw [graph_edges_eq_forbidden_add_marked L,
      graph_edges_eq_forbidden_add_marked (pruneUnwitnessed L), hf]
  push_cast
  ring

theorem scaledPotential_prune_le {q p : Nat} (hp : p ≤ q) :
    scaledPotential q p (pruneUnwitnessed L) ≤ scaledPotential q p L := by
  rw [← sub_nonneg, scaledPotential_prune_gap]
  have he : (pruneUnwitnessed L).graph.edgeFinset.card ≤ L.graph.edgeFinset.card :=
    Finset.card_le_card (edgeFinset_mono (prune_graph_le L))
  exact mul_nonneg (by omega) (by omega)

/-- High vertices contribute at most five extra forbidden neighbours under the
inherited cap ten. The inequality counts each forbidden edge twice. -/
theorem forbidden_budget_cap10 (hD : ∀ v, L.forbidden.degree v ≤ 10) :
    2 * L.forbidden.edgeFinset.card ≤ Fintype.card V * 5 + highCount L * 5 := by
  let H := highVertices L
  have hPoint (x : V) : L.forbidden.degree x ≤ 5 + if x ∈ H then 5 else 0 := by
    by_cases hx : x ∈ H
    · rw [if_pos hx]
      exact hD x
    · rw [if_neg hx]
      have : ¬ 6 ≤ L.forbidden.degree x := fun h => hx (by simp [H, highVertices, h])
      omega
  rw [← L.forbidden.sum_degrees_eq_twice_card_edges]
  calc
    _ ≤ ∑ x : V, (5 + if x ∈ H then 5 else 0) := sum_le_sum fun x _ => hPoint x
    _ = _ := by simp [sum_add_distrib, highCount, H]

theorem q55_forbidden_edge_count_le167 (hOrder : Fintype.card V = 55)
    (hD : ∀ v, L.forbidden.degree v ≤ 10) (hHigh : highCount L ≤ 12) :
    L.forbidden.edgeFinset.card ≤ 167 := by
  have := forbidden_budget_cap10 L hD
  omega

#print axioms scaledPotential_prune_gap
#print axioms scaledPotential_prune_le
#print axioms highCount_prune_eq
#print axioms forbidden_degree_cap_induce
#print axioms q55_forbidden_edge_count_le167

end Erdos151.Order67.Generalisation12.Luna
