import Order67Generalisation12LabelledLuna

namespace Erdos151.Order67.Generalisation12.Luna

open Finset SimpleGraph
open scoped BigOperators Classical

/-- Across a family of rooted supports, each vertex can be retained only by one of its
marked neighbors. Consequently, the selected positive-part costs are bounded by the
marked-degree weighted cost in the ambient graph. -/
theorem sum_root_selected_cost_le_marked_degree
    {V : Type*} [Fintype V] [DecidableEq V]
    (L : LabelledGraph V) [DecidableRel L.graph.Adj]
    [DecidableRel L.forbidden.Adj]
    (I : V → Finset V) (cost : V → Nat)
    (hSelected : ∀ v x, x ∈ I v → (markedGraph L).Adj v x) :
    (∑ v : V, ∑ x ∈ I v, cost x) ≤
      ∑ x : V, markedDegree L x * cost x := by
  classical
  let K : V → Finset V := fun x => univ.filter fun v => x ∈ I v
  have hK (x : V) : K x ⊆ (markedGraph L).neighborFinset x := by
    intro v hv
    have hvI : x ∈ I v := (mem_filter.mp hv).2
    have hAdj := hSelected v x hvI
    exact ((markedGraph L).mem_neighborFinset x v).mpr hAdj.symm
  have hDeg (x : V) : (K x).card ≤ markedDegree L x := by
    calc
      (K x).card ≤ ((markedGraph L).neighborFinset x).card := card_le_card (hK x)
      _ = markedDegree L x := by
        have hfilter : (markedGraph L).neighborFinset x =
            (L.graph.neighborFinset x).filter (fun y => ¬ L.forbidden.Adj x y) := by
          ext y
          simp only [SimpleGraph.mem_neighborFinset, mem_filter]
          rfl
        rw [hfilter]
        rfl
  have hSwap : (∑ v : V, ∑ x ∈ I v, cost x) =
      ∑ x : V, (K x).card * cost x := by
    calc
      _ = ∑ v : V, ∑ x : V, if x ∈ I v then cost x else 0 := by
        apply sum_congr rfl
        intro v hv
        simp
      _ = ∑ x : V, ∑ v : V, if x ∈ I v then cost x else 0 := by
        rw [Finset.sum_comm]
      _ = ∑ x : V, (K x).card * cost x := by
        apply sum_congr rfl
        intro x hx
        calc
          (∑ v : V, if x ∈ I v then cost x else 0) =
              ∑ v ∈ univ.filter (fun v => x ∈ I v), cost x := by
            rw [← Finset.sum_filter]
          _ = (univ.filter (fun v => x ∈ I v)).card * cost x := by simp
          _ = (K x).card * cost x := by simp [K]
  rw [hSwap]
  exact sum_le_sum fun x _ => Nat.mul_le_mul_right (cost x) (hDeg x)

#print axioms sum_root_selected_cost_le_marked_degree

end Erdos151.Order67.Generalisation12.Luna
