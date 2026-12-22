import Order67Generalisation10RootLunaCore
import Order67ResidualRootBudget

/-! Exact edge and degree ledger for the physical root deletion. -/

namespace Erdos151.Order67.Generalisation10.RootLuna

open Finset SimpleGraph
open scoped Classical

/-- Active neighborhood vertices have a common neighbor with the root, so no retained
active support vertex forms a bare edge to the root. -/
theorem root_no_bare_on_retained
    {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n)
    (I : Finset (G.neighborFinset v)) (hMax :
      Erdos151.Order67.Generalisation10.RootLuna.activeMaximal
        (G.induce (G.neighborFinset v : Set (Fin n))) I)
    (x : Fin n)
    (hx : x ∈ I.map (Function.Embedding.subtype (fun y => y ∈ G.neighborFinset v)) ∪
      Gᶜ.neighborFinset v) : ¬ Bare G v x := by
  let N := G.neighborFinset v
  let S := Gᶜ.neighborFinset v
  let e : G.neighborFinset v ↪ Fin n := Function.Embedding.subtype (fun y => y ∈ N)
  let I' := I.map e
  let H := G.induce (N : Set (Fin n))
  rcases mem_union.mp hx with hxI | hxS
  · obtain ⟨i, hi, rfl⟩ := mem_map.mp hxI
    have hiActive : i ∈ Erdos151.Order67.Generalisation10.RootLuna.active H := hMax.1 i hi
    have hdegree : 0 < H.degree i := (mem_filter.mp hiActive).2
    have hCard : 0 < (H.neighborFinset i).card := by
      rw [H.card_neighborFinset_eq_degree]
      exact hdegree
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hCard
    have hiw : H.Adj i w := (H.mem_neighborFinset i w).mp hw
    intro hBare
    apply hBare.2
    refine ⟨w.1, ?_, ?_⟩
    · exact G.adj_symm ((G.mem_neighborFinset v w.1).mp w.2)
    · exact G.adj_symm hiw
  · intro hBare
    have hnot : ¬ G.Adj v x := by
      exact ((G.compl_adj v x).mp ((Gᶜ.mem_neighborFinset v x).mp hxS)).2
    exact hnot hBare.1

/-- An edge of a triangle through the root cannot join two retained support vertices:
both root-neighbors lie in the independent active support. -/
theorem root_no_triangle_on_retained
    {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n)
    (I : Finset (G.neighborFinset v))
    (hI : (G.induce (G.neighborFinset v : Set (Fin n))).IsIndepSet (I : Set _))
    (x y : Fin n)
    (hx : x ∈ I.map (Function.Embedding.subtype (fun z => z ∈ G.neighborFinset v)) ∪
      Gᶜ.neighborFinset v)
    (hy : y ∈ I.map (Function.Embedding.subtype (fun z => z ∈ G.neighborFinset v)) ∪
      Gᶜ.neighborFinset v) :
    ¬ (G.Adj v x ∧ G.Adj v y ∧ G.Adj x y) := by
  classical
  let N := G.neighborFinset v
  let e : N ↪ Fin n := Function.Embedding.subtype (fun z => z ∈ N)
  let I' := I.map e
  have hIind : G.IsIndepSet (I' : Set (Fin n)) := by
    intro a ha b hb hne hab
    obtain ⟨a₀, ha₀, rfl⟩ := mem_map.mp ha
    obtain ⟨b₀, hb₀, rfl⟩ := mem_map.mp hb
    exact hI ha₀ hb₀ (fun h => hne (congrArg e h)) hab
  intro hTriangle
  have hxI : x ∈ I' := by
    rcases mem_union.mp hx with hxI | hxS
    · exact hxI
    · have hnot : ¬ G.Adj v x :=
        ((G.compl_adj v x).mp ((Gᶜ.mem_neighborFinset v x).mp hxS)).2
      exact False.elim (hnot hTriangle.1)
  have hyI : y ∈ I' := by
    rcases mem_union.mp hy with hyI | hyS
    · exact hyI
    · have hnot : ¬ G.Adj v y :=
        ((G.compl_adj v y).mp ((Gᶜ.mem_neighborFinset v y).mp hyS)).2
      exact False.elim (hnot hTriangle.2.1)
  by_cases hxy : x = y
  · subst y
    exact G.irrefl hTriangle.2.2
  · exact hIind hxI hyI hxy hTriangle.2.2

/-- Exact ledger for retaining an independent subset of the root neighborhood and all
nonneighbors of the root. -/
theorem root_deletion_edge_identity {n : Nat} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (v : Fin n) (I : Finset (G.neighborFinset v))
    (hI : (G.induce (G.neighborFinset v : Set (Fin n))).IsIndepSet (I : Set _)) :
    (∑ y ∈ G.neighborFinset v, G.degree y) +
        (G.induce ((I.map (Function.Embedding.subtype (fun y => y ∈ G.neighborFinset v)) ∪
          Gᶜ.neighborFinset v : Finset (Fin n)) : Set (Fin n))).edgeFinset.card =
      G.edgeFinset.card +
        I.sum (fun i => G.degree i.1 - 1) +
        (G.induce ((G.neighborFinset v \ I.map
          (Function.Embedding.subtype (fun y => y ∈ G.neighborFinset v)) : Finset (Fin n)) :
            Set (Fin n))).edgeFinset.card := by
  classical
  let N := G.neighborFinset v
  let S := Gᶜ.neighborFinset v
  let e : G.neighborFinset v ↪ Fin n := Function.Embedding.subtype (fun y => y ∈ N)
  let I' := I.map e
  let W := N \ I'
  have hISub : I' ⊆ N := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact i.property
  have hIind : G.IsIndepSet (I' : Set (Fin n)) := by
    intro x hx y hy hne hxy
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
    exact hI ha hb (fun h => hne (congrArg e h)) hxy
  have hIedge : (G.induce (I' : Set (Fin n))).edgeFinset.card = 0 := by
    have hBot : G.induce (I' : Set (Fin n)) = ⊥ := by
      ext x y
      constructor
      · intro hxy
        have hxy' : G.Adj x.1 y.1 := hxy
        by_cases hne : x.1 = y.1
        · rw [hne] at hxy'
          exact G.irrefl hxy'
        · exact hIind x.2 y.2 hne hxy'
      · intro hxy
        simpa using hxy
    simp [hBot]
  have hWdef : W = N \ I' := rfl
  have hNunion : I' ∪ W = N := by
    dsimp [W]
    exact union_sdiff_of_subset hISub
  have hNdis : Disjoint I' W := by
    apply Finset.disjoint_left.mpr
    intro x hxI hxW
    exact (mem_sdiff.mp hxW).2 hxI
  have hSdis : Disjoint I' S := by
    apply Finset.disjoint_left.mpr
    intro x hxI hxS
    have hxN : x ∈ N := hISub hxI
    exact ((G.compl_adj v x).mp ((Gᶜ.mem_neighborFinset v x).mp hxS)).2
      ((G.mem_neighborFinset v x).mp hxN)
  have hJResidual : (I' ∪ S) \ I' = S := by
    ext x
    constructor
    · intro hx
      rcases mem_sdiff.mp hx with ⟨hxUnion, hxNotI⟩
      rcases mem_union.mp hxUnion with hxI | hxS
      · exact False.elim (hxNotI hxI)
      · exact hxS
    · intro hxS
      apply mem_sdiff.mpr
      refine ⟨mem_union.mpr (Or.inr hxS), ?_⟩
      intro hxI
      exact (Finset.disjoint_left.mp hSdis) hxI hxS
  have hJPart := residue_induced_edge_partition (G := G) (R := I' ∪ S) (T := I') subset_union_left
  dsimp only at hJPart
  rw [hJResidual] at hJPart
  have hWPart := residue_induced_edge_partition (G := G) (R := N) (T := I') hISub
  dsimp only at hWPart
  have hRootSum : (∑ y ∈ N, G.degree y) = N.card +
      2 * (G.induce (N : Set (Fin n))).edgeFinset.card +
      (∑ y ∈ N, (S.filter (G.Adj y)).card) := by
    calc
      _ = ∑ y ∈ N, (1 + (N.filter (G.Adj y)).card + (S.filter (G.Adj y)).card) := by
        apply sum_congr rfl
        intro y hy
        exact residual_root_neighbor_degree G v y ((G.mem_neighborFinset v y).mp hy)
      _ = N.card + (∑ y ∈ N, (N.filter (G.Adj y)).card) +
          (∑ y ∈ N, (S.filter (G.Adj y)).card) := by
        simp [sum_add_distrib, Nat.add_assoc]
      _ = _ := by rw [residue_internal_degree_sum G N]
  have hCrossS : (∑ y ∈ N, (S.filter (G.Adj y)).card) =
      ∑ y ∈ S, (N.filter (G.Adj y)).card := sum_induced_cross_contacts_comm S N
  have hRootPart := residual_root_edge_partition G v
  change G.edgeFinset.card = G.degree v + (G.induce (N : Set (Fin n))).edgeFinset.card +
    (G.induce (S : Set (Fin n))).edgeFinset.card + ∑ y ∈ N, (S.filter (G.Adj y)).card at hRootPart
  have hJCross : (∑ y ∈ S, (I'.filter (G.Adj y)).card) =
      ∑ i ∈ I', (S.filter (G.Adj i)).card := sum_induced_cross_contacts_comm I' S
  have hWCross : (∑ y ∈ W, (I'.filter (G.Adj y)).card) =
      ∑ i ∈ I', (W.filter (G.Adj i)).card := sum_induced_cross_contacts_comm I' W
  have hNoI (i : Fin n) (hi : i ∈ I') : I'.filter (G.Adj i) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hAdj := (mem_filter.mp hx).2
    by_cases hxi : x = i
    · subst x
      exact G.irrefl hAdj
    · exact hIind (mem_filter.mp hx).1 hi hxi (G.adj_symm hAdj)
  have hISplit : (∑ i ∈ I', (N.filter (G.Adj i)).card) =
      ∑ i ∈ I', (W.filter (G.Adj i)).card := by
    apply sum_congr rfl
    intro i hi
    have hFilter : N.filter (G.Adj i) =
        (I'.filter (G.Adj i)) ∪ (W.filter (G.Adj i)) := by
      rw [← hNunion, filter_union]
    rw [hFilter, card_union_of_disjoint]
    · simp [hNoI i hi]
    · exact hNdis.mono (filter_subset _ _) (filter_subset _ _)
  have hDegI : I'.sum (fun i => G.degree i - 1) =
      (∑ i ∈ I', (W.filter (G.Adj i)).card) +
        (∑ i ∈ I', (S.filter (G.Adj i)).card) := by
    have hPoint (i : Fin n) (hi : i ∈ I') :
        G.degree i - 1 = (N.filter (G.Adj i)).card + (S.filter (G.Adj i)).card := by
      have hiN : i ∈ N := hISub hi
      have hdeg : G.degree i = 1 + (N.filter (G.Adj i)).card + (S.filter (G.Adj i)).card := by
        simpa [N, S] using residual_root_neighbor_degree G v i ((G.mem_neighborFinset v i).mp hiN)
      rw [hdeg]
      omega
    calc
      _ = ∑ i ∈ I', ((N.filter (G.Adj i)).card + (S.filter (G.Adj i)).card) := by
        exact sum_congr rfl hPoint
      _ = (∑ i ∈ I', (N.filter (G.Adj i)).card) +
          (∑ i ∈ I', (S.filter (G.Adj i)).card) := by rw [sum_add_distrib]
      _ = _ := by rw [hISplit]
  have hJPart' : (G.induce ((I' ∪ S : Finset (Fin n)) : Set (Fin n))).edgeFinset.card =
      (G.induce (I' : Set (Fin n))).edgeFinset.card +
        (G.induce (S : Set (Fin n))).edgeFinset.card +
        ∑ y ∈ S, (I'.filter (G.Adj y)).card := hJPart
  have hWPart' : (G.induce (N : Set (Fin n))).edgeFinset.card =
      (G.induce (I' : Set (Fin n))).edgeFinset.card +
        (G.induce (W : Set (Fin n))).edgeFinset.card +
        ∑ y ∈ W, (I'.filter (G.Adj y)).card := hWPart
  have hNcard : N.card = G.degree v := by simpa [N] using G.card_neighborFinset_eq_degree v
  have hAlgebra : (∑ y ∈ N, G.degree y) +
      (G.induce ((I' ∪ S : Finset (Fin n)) : Set (Fin n))).edgeFinset.card =
      G.edgeFinset.card + I'.sum (fun i => G.degree i - 1) +
        (G.induce (W : Set (Fin n))).edgeFinset.card := by
    rw [hRootSum, hJPart', hRootPart, hDegI, hWPart', hIedge, hJCross, hWCross, hNcard]
    omega
  have hMapSum : I'.sum (fun i => G.degree i - 1) =
      I.sum (fun i => G.degree (e i) - 1) := by
    dsimp [I']
    rw [sum_map]
  change (∑ y ∈ N, G.degree y) +
      (G.induce ((I' ∪ S : Finset (Fin n)) : Set (Fin n))).edgeFinset.card =
      G.edgeFinset.card + I.sum (fun i => G.degree (e i) - 1) +
        (G.induce (W : Set (Fin n))).edgeFinset.card
  rw [← hMapSum]
  simpa [e]

#print axioms root_deletion_edge_identity
#print axioms root_no_bare_on_retained
#print axioms root_no_triangle_on_retained

end Erdos151.Order67.Generalisation10.RootLuna
