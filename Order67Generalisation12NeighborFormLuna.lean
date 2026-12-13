import Order67Generalisation12WeightedRootLuna

/-! The unpruned deletion identity in the all-neighbors presentation of G12 equation (3). -/

namespace Erdos151.Order67.Generalisation12.Luna

open Finset SimpleGraph
open scoped BigOperators Classical

/-- Rewrite the deleted-tail identity by summing over every root-neighbor, then subtracting the
retained support's corrected deficit. This is exactly the form used in the G12 ledger. -/
theorem weighted_root_deletion_identity_all_neighbors
    {V : Type*} [Fintype V] [DecidableEq V]
    (L : LabelledGraph V) [DecidableRel L.graph.Adj]
    [DecidableRel L.forbidden.Adj] (q p : Nat) (hpq : p ≤ q)
    (v : V) (I : Finset V)
    (hIneigh : I ⊆ L.graph.neighborFinset v)
    (hIrootMarked : ∀ x ∈ I, (markedGraph L).Adj v x) :
    let N := L.graph.neighborFinset v
    let T := N \ I
    let R := rootDeletionVertices L.graph v I
    scaledPotential q p L =
      scaledPotential q p (induceLabelled L R) +
        (∑ x ∈ N, scaledDegreeDeficit q p L x) -
        (∑ x ∈ I,
          (scaledDegreeDeficit q p L x - ((q - p : Nat) : Int))) -
        ((q - p : Nat) : Int) *
          (L.graph.induce (T : Set V)).edgeFinset.card := by
  classical
  dsimp only
  let N := L.graph.neighborFinset v
  let T := N \ I
  have hDis : Disjoint I T := by
    apply Finset.disjoint_left.mpr
    intro x hxI hxT
    exact (mem_sdiff.mp hxT).2 hxI
  have hNsplit : I ∪ T = N := union_sdiff_of_subset hIneigh
  let c : Int := ((q - p : Nat) : Int)
  have hSum : (∑ x ∈ N, scaledDegreeDeficit q p L x) -
        (∑ x ∈ I, (scaledDegreeDeficit q p L x - c)) =
      (∑ x ∈ T, scaledDegreeDeficit q p L x) + c * I.card := by
    calc
      _ = (∑ x ∈ I, scaledDegreeDeficit q p L x) +
            (∑ x ∈ T, scaledDegreeDeficit q p L x) -
            (∑ x ∈ I, (scaledDegreeDeficit q p L x - c)) := by
        rw [← hNsplit, Finset.sum_union hDis]
      _ = _ := by
        simp [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        ring
  have hBase := weighted_root_deletion_identity
    L q p hpq v I hIneigh hIrootMarked
  dsimp only at hBase
  dsimp [c] at hSum ⊢
  linear_combination hBase - hSum

#print axioms weighted_root_deletion_identity_all_neighbors

end Erdos151.Order67.Generalisation12.Luna
