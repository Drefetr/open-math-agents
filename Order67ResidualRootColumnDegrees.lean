import Order67ResidualRootTriplePhysical
import Order67ResidualRootBudget

/-! The degree of a nonneighbor from its side and the crossing column. -/
namespace Erdos151.Order67

open Finset SimpleGraph

def residualRootColumnDegree (s d : Nat) (outside : Array Nat) (masks : Nat → Nat) (j : Nat) : Nat :=
  ((List.range s).filter (residualRootOutsideAdj outside j)).length +
    ((List.range d).filter fun i => (masks i).testBit j).length

open Classical in
theorem residual_root_labeled_column_degree {n s d : Nat} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (v : Fin n) (outside : Array Nat)
    (eS : Fin s ↪ Fin n) (eN : Fin d ↪ Fin n)
    (hS : univ.map eS = Gᶜ.neighborFinset v) (hN : univ.map eN = G.neighborFinset v)
    (hOut : ∀ a b, G.Adj (eS a) (eS b) ↔ (atlasGraphOfRows outside)ᶜ.Adj a b) (j : Fin s) :
    G.degree (eS j) = residualRootColumnDegree s d outside
      (fun i => rootMaskCode (residualRootLabeledSelection G eS eN i)) j.val := by
  let N := G.neighborFinset v
  let S := Gᶜ.neighborFinset v
  have hx : Gᶜ.Adj v (eS j) := by
    apply (Gᶜ.mem_neighborFinset _ _).mp
    rw [← hS]
    exact mem_map.mpr ⟨j, mem_univ _, rfl⟩
  have hDegree := residual_root_nonneighbor_degree G v (eS j) ((G.compl_adj _ _).mp hx).2
  have hSide : (S.filter (G.Adj (eS j))).card =
      ((List.range s).filter (residualRootOutsideAdj outside j.val)).length := by
    rw [residual_labeled_filter_card eS S hS, residual_range_filter_card]
    congr 1
    ext a
    simp [hOut, residualRootOutsideAdj_iff outside j a]
  have hCross : (N.filter (G.Adj (eS j))).card =
      ((List.range d).filter fun i =>
        (rootMaskCode (residualRootLabeledSelection G eS eN i)).testBit j.val).length := by
    rw [residual_labeled_filter_card eN N hN, residual_range_filter_card]
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and]
    exact (G.adj_comm (eS j) (eN i)).trans (residual_root_labeled_cross_bit eS eN i j).symm
  change G.degree (eS j) = (N.filter (G.Adj (eS j))).card + (S.filter (G.Adj (eS j))).card at hDegree
  rw [hDegree, hSide, hCross]
  exact Nat.add_comm _ _

end Erdos151.Order67
