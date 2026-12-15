import Order67Generalisation12PruneLuna
import Order67Reduction

/-! Identify the hereditary labels with the bare edges in the original graph and after pruning. -/
namespace Erdos151.Order67.Generalisation12.Luna
open Finset SimpleGraph
open scoped Classical

def labelOriginal {n : Nat} (G : SimpleGraph (Fin n)) : LabelledGraph (Fin n) where
  graph := G
  forbidden := {
    Adj := Bare G
    symm.symm := fun _ _ h => ⟨h.1.symm,fun ⟨z,h₁,h₂⟩ => h.2 ⟨z,h₂,h₁⟩⟩
    loopless.irrefl := fun _ h => G.irrefl h.1
  }
  forbidden_subgraph := by intro x y h; exact h.1
  forbidden_no_triangle := by intro x y h z hz; exact h.2 ⟨z,hz⟩

theorem label_original_safe {n : Nat} (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) :
    Safe (labelOriginal G) T ↔ Erdos151.Order67.Safe G T := Iff.rfl

theorem forbidden_degree_of_original {n : Nat} (G : SimpleGraph (Fin n)) (v : Fin n) :
    (labelOriginal G).forbidden.degree v=bareDegree G v := by
  classical
  rw [←(labelOriginal G).forbidden.card_neighborFinset_eq_degree]
  unfold bareDegree
  congr 1
  ext x
  simp only [mem_neighborFinset,mem_filter,mem_univ,true_and]
  rfl

theorem original_high_count {n : Nat} (G : SimpleGraph (Fin n)) :
    highCount (labelOriginal G)=Erdos151.Order67.highCount G := by
  classical
  simp only [highCount,highVertices,Erdos151.Order67.highCount,forbidden_degree_of_original]

theorem pruned_forbidden_iff_bare {n : Nat} (L : LabelledGraph (Fin n)) (x y : Fin n) :
    (pruneUnwitnessed L).forbidden.Adj x y ↔ Bare (pruneUnwitnessed L).graph x y := by
  constructor
  · intro h
    exact ⟨(pruneUnwitnessed L).forbidden_subgraph h,fun ⟨z,hz⟩ => (pruneUnwitnessed L).forbidden_no_triangle h z hz⟩
  · intro h
    by_contra nb
    exact h.2 (marked_edges_pruned_witnessed L (show (markedGraph (pruneUnwitnessed L)).Adj x y from ⟨h.1,nb⟩))

theorem pruned_ordinary_safe_iff {n : Nat} (L : LabelledGraph (Fin n)) (T : Finset (Fin n)) :
    Erdos151.Order67.Safe (pruneUnwitnessed L).graph T ↔ Safe L T := by
  rw [←safe_prune_iff L T]
  unfold Erdos151.Order67.Safe Safe
  simp only [pruned_forbidden_iff_bare]

theorem pruned_high_count_eq {n : Nat} (L : LabelledGraph (Fin n)) :
    Erdos151.Order67.highCount (pruneUnwitnessed L).graph = highCount L := by
  classical
  have row (v : Fin n) : bareDegree (pruneUnwitnessed L).graph v = L.forbidden.degree v := by
    rw [←L.forbidden.card_neighborFinset_eq_degree]
    unfold bareDegree
    congr 1
    ext x
    simp only [mem_filter,mem_univ,true_and,mem_neighborFinset]
    exact (pruned_forbidden_iff_bare L v x).symm
  simp only [Erdos151.Order67.highCount,highCount,highVertices,row]

#print axioms label_original_safe
#print axioms forbidden_degree_of_original
#print axioms original_high_count
#print axioms pruned_forbidden_iff_bare
#print axioms pruned_ordinary_safe_iff
#print axioms pruned_high_count_eq
end Erdos151.Order67.Generalisation12.Luna