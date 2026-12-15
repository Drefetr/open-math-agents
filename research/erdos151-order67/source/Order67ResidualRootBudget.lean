import Order67TenAnchorResidueBudget

/-! Split ordinary degrees and edges around a vertex into its neighborhood,
its nonneighbors, and their crossing edges. -/
namespace Erdos151.Order67

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem nonneighbors_eq_sdiff (v : V) :
    univ \ insert v (G.neighborFinset v) = Gᶜ.neighborFinset v := by
  ext x
  simp [compl_adj, ne_comm, not_or]

private theorem root_side_disjoint (v : V) : Disjoint (G.neighborFinset v) (Gᶜ.neighborFinset v) :=
  Finset.disjoint_left.mpr fun x hx hs =>
    ((G.compl_adj v x).mp ((Gᶜ.mem_neighborFinset v x).mp hs)).2 ((G.mem_neighborFinset v x).mp hx)

/-- A neighbor of the root has one edge to it and all other edges within the two sides. -/
theorem residual_root_neighbor_degree (v x : V) (hx : G.Adj v x) :
    G.degree x = 1 + ((G.neighborFinset v).filter (G.Adj x)).card +
      ((Gᶜ.neighborFinset v).filter (G.Adj x)).card := by
  let N := G.neighborFinset v
  let S := Gᶜ.neighborFinset v
  have hNeigh : G.neighborFinset x = insert v ((N.filter (G.Adj x)) ∪ (S.filter (G.Adj x))) := by
    ext y
    by_cases hy : y = v
    · subst y
      simp [G.adj_symm hx]
    · have hSide : G.Adj v y ∨ (¬ G.Adj v y ∧ v ≠ y) := by
        by_cases h : G.Adj v y
        · exact Or.inl h
        · exact Or.inr ⟨h, Ne.symm hy⟩
      simp only [mem_insert, mem_union, mem_filter, N, S, mem_neighborFinset, compl_adj, hy, false_or]
      tauto
  have hRoot : v ∉ N.filter (G.Adj x) ∪ S.filter (G.Adj x) := by simp [N, S]
  have hDis := (root_side_disjoint G v).mono (filter_subset (G.Adj x) N) (filter_subset (G.Adj x) S)
  rw [← G.card_neighborFinset_eq_degree, hNeigh, card_insert_of_notMem hRoot, card_union_of_disjoint hDis]
  simp [N, S, Nat.add_comm, Nat.add_left_comm]

/-- A nonneighbor of the root has all its neighbors in the two sides. -/
theorem residual_root_nonneighbor_degree (v x : V) (hx : ¬ G.Adj v x) :
    G.degree x = ((G.neighborFinset v).filter (G.Adj x)).card +
      ((Gᶜ.neighborFinset v).filter (G.Adj x)).card := by
  let N := G.neighborFinset v
  let S := Gᶜ.neighborFinset v
  have hxv : ¬ G.Adj x v := fun h => hx h.symm
  have hNeigh : G.neighborFinset x = (N.filter (G.Adj x)) ∪ (S.filter (G.Adj x)) := by
    ext y
    by_cases hy : y = v
    · subst y
      simp [hxv]
    · by_cases hNear : G.Adj v y <;>
        simp [N, S, G.compl_adj, hNear, Ne.symm hy]
  have hDis := (root_side_disjoint G v).mono (filter_subset (G.Adj x) N) (filter_subset (G.Adj x) S)
  rw [← G.card_neighborFinset_eq_degree, hNeigh, card_union_of_disjoint hDis]

/-- The edge budget is the exact sum of the two induced edge counts, the
root degree, and the cut between the neighbors and nonneighbors. -/
theorem residual_root_edge_partition (v : V) :
    let N := G.neighborFinset v
    let S := Gᶜ.neighborFinset v
    G.edgeFinset.card =
      G.degree v + (G.induce (N : Set V)).edgeFinset.card +
      (G.induce (S : Set V)).edgeFinset.card + ∑ x ∈ N, (S.filter (G.Adj x)).card := by
  let N := G.neighborFinset v
  let S := Gᶜ.neighborFinset v
  let R := insert v N
  have hAll := residue_induced_edge_partition (G := G) (R := univ) (T := R) (subset_univ _)
  dsimp only at hAll
  let f : (G.induce ((univ : Finset V) : Set V)) ≃g G :=
    ⟨⟨Subtype.val, fun x => ⟨x, mem_univ x⟩, fun x => Subtype.eta _ _, fun _ => rfl⟩, Iff.rfl⟩
  have hUniv := f.card_edgeFinset_eq
  have hS : univ \ R = S := nonneighbors_eq_sdiff G v
  rw [hUniv, hS] at hAll
  have hFilter (x : V) (hx : x ∈ S) : R.filter (G.Adj x) = N.filter (G.Adj x) := by
    have hvx := ((G.compl_adj v x).mp ((Gᶜ.mem_neighborFinset v x).mp hx)).2
    have hxv : ¬ G.Adj x v := fun h => hvx (G.adj_symm h)
    simp [R, filter_insert, hxv]
  have hCross : (∑ x ∈ S, (R.filter (G.Adj x)).card) = ∑ x ∈ N, (S.filter (G.Adj x)).card :=
    (sum_congr rfl fun x hx => congrArg card (hFilter x hx)).trans
      (sum_induced_cross_contacts_comm (G := G) N S)
  rw [hCross] at hAll
  have hRoot := residue_induced_edge_partition (G := G) (R := R) (T := N) (subset_insert _ _)
  dsimp only at hRoot
  have hvN : v ∉ N := by simp [N]
  have hDiff : R \ N = {v} := by ext x; by_cases hx : x = v <;> simp [R, hx, hvN]
  rw [hDiff, sum_singleton] at hRoot
  have hOne : (G.induce (({v} : Finset V) : Set V)).edgeFinset.card = 0 := by
    have h := (G.induce (({v} : Finset V) : Set V)).card_edgeFinset_le_card_choose_two
    simpa using h
  have hDeg : (N.filter (G.Adj v)).card = G.degree v := by
    rw [filter_eq_self.mpr (fun x hx => (G.mem_neighborFinset v x).mp hx)]
    exact G.card_neighborFinset_eq_degree v
  rw [hOne, hDeg] at hRoot
  change G.edgeFinset.card = G.degree v + (G.induce (N : Set V)).edgeFinset.card +
    (G.induce (S : Set V)).edgeFinset.card + ∑ x ∈ N, (S.filter (G.Adj x)).card
  rw [hRoot] at hAll
  omega

end Erdos151.Order67
