import Order67Generalisation12DeletionLuna
import Order67Generalisation12RootDeletionLuna

/-! Exact weighted charge of deleting the root and unretained neighbours. -/
namespace Erdos151.Order67.Generalisation12.Luna

open Finset SimpleGraph
open scoped BigOperators Classical

/-- Induced edge counts respect equality of their vertex Finsets. -/
theorem induced_edge_card_congr {V : Type*} [Fintype V] [DecidableEq V]
    (Q : SimpleGraph V) [DecidableRel Q.Adj] (A B : Finset V) (h : A = B) :
    (Q.induce (A : Set V)).edgeFinset.card =
      (Q.induce (B : Set V)).edgeFinset.card := by
  subst B
  rfl

#print axioms induced_edge_card_congr

/-- The potential `q e - p m` for a labelled graph. -/
noncomputable def scaledPotential {V : Type*} [Fintype V] [DecidableEq V]
    (q p : Nat) (L : LabelledGraph V) [DecidableRel L.graph.Adj]
    [DecidableRel L.forbidden.Adj] : Int :=
  (q : Int) * L.graph.edgeFinset.card -
    (p : Int) * (markedGraph L).edgeFinset.card

/-- The weighted degree appearing in the deletion ledger. -/
def scaledDegreeDeficit {V : Type*} [Fintype V] [DecidableEq V]
    (q p : Nat) (L : LabelledGraph V) [DecidableRel L.graph.Adj]
    [DecidableRel L.forbidden.Adj] (x : V) : Int :=
  (q : Int) * L.graph.degree x - (p : Int) * markedDegree L x

/-- Every edge between two root-neighbors is marked, since a forbidden edge cannot lie in a
triangle. -/
theorem marked_edge_between_root_neighbors {V : Type*} [Fintype V] [DecidableEq V]
    (L : LabelledGraph V) [DecidableRel L.graph.Adj]
    [DecidableRel L.forbidden.Adj] (v x y : V)
    (hx : x ∈ L.graph.neighborFinset v) (hy : y ∈ L.graph.neighborFinset v)
    (hxy : L.graph.Adj x y) : (markedGraph L).Adj x y := by
  refine ⟨hxy, ?_⟩
  intro hForbidden
  exact L.forbidden_no_triangle hForbidden v ⟨
    (L.graph.mem_neighborFinset v x).mp hx,
    (L.graph.mem_neighborFinset v y).mp hy⟩

/-- Degree in the marked subgraph agrees with the marked-degree count. -/
theorem markedDegree_eq_markedGraph_degree {V : Type*} [Fintype V] [DecidableEq V]
    (L : LabelledGraph V) [DecidableRel L.graph.Adj]
    [DecidableRel L.forbidden.Adj] (x : V) :
    markedDegree L x = (markedGraph L).degree x := by
  classical
  have hN : (markedGraph L).neighborFinset x =
      (L.graph.neighborFinset x).filter (fun y => ¬ L.forbidden.Adj x y) := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, mem_filter]
    rfl
  unfold markedDegree
  rw [← (markedGraph L).card_neighborFinset_eq_degree, hN]

/-- Removing the root and all neighbors outside I changes the graph potential by the exact
weighted degree and retained-link terms. This is the unpruned-child identity. -/
theorem weighted_root_deletion_identity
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
        (∑ x ∈ T, scaledDegreeDeficit q p L x) +
        ((q - p : Nat) : Int) * I.card -
        ((q - p : Nat) : Int) * (L.graph.induce (T : Set V)).edgeFinset.card := by
  classical
  dsimp only
  let N := L.graph.neighborFinset v
  let T := N \ I
  let R := rootDeletionVertices L.graph v I
  let M := markedGraph L
  have hDis : Disjoint I T := by
    apply Finset.disjoint_left.mpr
    intro x hxI hxT
    exact (mem_sdiff.mp hxT).2 hxI
  have hIN : I ⊆ N := hIneigh
  have hNsplit : I ∪ T = N := union_sdiff_of_subset hIN
  have hvT : v ∉ T := by
    intro hv
    have hvN := (mem_sdiff.mp hv).1
    exact L.graph.irrefl ((L.graph.mem_neighborFinset v v).mp hvN)
  have hR : R = univ \ insert v T := by
    dsimp [R, T, N]
    ext x
    constructor
    · intro hx
      rcases mem_union.mp hx with hxI | hxS
      · have hxN := hIN hxI
        have hxNe : x ≠ v := by
          intro hEq
          subst x
          exact L.graph.irrefl ((L.graph.mem_neighborFinset v v).mp hxN)
        have hxNotT : x ∉ L.graph.neighborFinset v \ I := by
          intro hxT
          exact (mem_sdiff.mp hxT).2 hxI
        exact mem_sdiff.mpr ⟨mem_univ _, by simpa [hxNe] using hxNotT⟩
      · have hNotAdj := (L.graph.compl_adj v x).mp
          ((L.graphᶜ.mem_neighborFinset v x).mp hxS)
        refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
        intro hxInsert
        rcases mem_insert.mp hxInsert with hEq | hxT
        · exact hNotAdj.1 hEq.symm
        · exact hNotAdj.2 ((L.graph.mem_neighborFinset v x).mp
            (mem_sdiff.mp hxT).1)
    · intro hx
      rcases mem_sdiff.mp hx with ⟨_, hxNot⟩
      have hxNe : x ≠ v := by
        intro hEq
        apply hxNot
        simp [hEq]
      have hxNotT : x ∉ L.graph.neighborFinset v \ I := by
        intro hxT
        exact hxNot (mem_insert_of_mem hxT)
      by_cases hAdj : L.graph.Adj v x
      · have hxN : x ∈ L.graph.neighborFinset v :=
          (L.graph.mem_neighborFinset v x).mpr hAdj
        have hxI : x ∈ I := by
          by_contra hxI
          exact hxNotT (mem_sdiff.mpr ⟨hxN, hxI⟩)
        exact mem_union_left _ hxI
      · change x ∈ I ∪ L.graphᶜ.neighborFinset v
        exact mem_union_right _ ((L.graphᶜ.mem_neighborFinset v x).mpr
          ((L.graph.compl_adj v x).mpr ⟨hxNe.symm, hAdj⟩))
  have hI_M : I ⊆ M.neighborFinset v := by
    intro x hx
    exact (M.mem_neighborFinset v x).mpr (hIrootMarked x hx)
  have hNsubset : N ⊆ I ∪ T := by
    rw [← hNsplit]
  have hMN : M.neighborFinset v ⊆ I ∪ T := by
    intro x hx
    have hxN : x ∈ N := by
      exact (L.graph.mem_neighborFinset v x).mpr
        ((M.mem_neighborFinset v x).mp hx).1
    exact hNsubset hxN
  have hDegG := root_degree_eq_support_add_tail L.graph v I T hDis hIN hNsubset
  have hDegM := root_degree_eq_support_add_tail M v I T hDis hI_M hMN
  have hGDel := root_deleted_edge_balance L.graph v T hvT
  have hMDel := root_deleted_edge_balance M v T hvT
  have hTiso : M.induce (T : Set V) ≃g L.graph.induce (T : Set V) := {
    toEquiv := Equiv.refl _
    map_rel_iff' := by
      intro x y
      constructor
      · intro hxy
        exact marked_edge_between_root_neighbors L v x.1 y.1
          ((mem_sdiff.mp x.2).1) ((mem_sdiff.mp y.2).1) hxy
      · exact fun h => h.1
  }
  have hTcard := hTiso.card_edgeFinset_eq
  rw [hTcard] at hMDel
  /- The identity map on the tail is a graph isomorphism because every edge inside the
  root-neighborhood is marked. -/
  have hGZ : (L.graph.edgeFinset.card : Int) +
      (L.graph.induce (T : Set V)).edgeFinset.card +
        (T.filter (L.graph.Adj v)).card =
      (L.graph.induce ((univ \ insert v T : Finset V) : Set V)).edgeFinset.card +
        L.graph.degree v + ∑ x ∈ T, L.graph.degree x := by
    exact_mod_cast hGDel
  have hGRCard := induced_edge_card_congr L.graph R (univ \ insert v T) hR
  rw [← hGRCard] at hGZ
  dsimp [R] at hGZ
  have hGChildIso :
      (induceLabelled L (rootDeletionVertices L.graph v I)).graph ≃g
        L.graph.induce (rootDeletionVertices L.graph v I : Set V) := {
    toEquiv := Equiv.refl _
    map_rel_iff' := by intro x y; rfl
  }
  have hGChildCard := hGChildIso.card_edgeFinset_eq
  rw [← hGChildCard] at hGZ
  have hMZ : ((markedGraph L).edgeFinset.card : Int) +
      (L.graph.induce (T : Set V)).edgeFinset.card +
        (T.filter ((markedGraph L).Adj v)).card =
      ((markedGraph L).induce ((univ \ insert v T : Finset V) : Set V)).edgeFinset.card +
        (markedGraph L).degree v + ∑ x ∈ T, (markedGraph L).degree x := by
    exact_mod_cast hMDel
  have hMarkDeg (x : V) : markedDegree L x = M.degree x :=
    markedDegree_eq_markedGraph_degree L x
  have hDsum : (∑ x ∈ T, scaledDegreeDeficit q p L x) =
      (q : Int) * (∑ x ∈ T, L.graph.degree x) -
        (p : Int) * (∑ x ∈ T, M.degree x) := by
    simp_rw [scaledDegreeDeficit, hMarkDeg]
    simp [Finset.sum_sub_distrib, Finset.mul_sum]
  have hDegGZ : (L.graph.degree v : Int) =
      (I.card : Int) + ((T.filter (L.graph.Adj v)).card : Int) := by
    exact_mod_cast hDegG
  have hDegMZ : (M.degree v : Int) =
      (I.card : Int) + ((T.filter (M.Adj v)).card : Int) := by
    exact_mod_cast hDegM
  have hChildIso : markedGraph (induceLabelled L R) ≃g M.induce (R : Set V) := {
    toEquiv := Equiv.refl _
    map_rel_iff' := by intro x y; rfl
  }
  have hChildCard := hChildIso.card_edgeFinset_eq
  have hRCard := induced_edge_card_congr M R (univ \ insert v T) hR
  have hChildCard' := hChildCard.trans hRCard
  rw [← hChildCard'] at hMZ
  dsimp [R] at hMZ
  have hRoot : (q : Int) - (p : Int) = ((q - p : Nat) : Int) := by
    omega
  dsimp [scaledPotential]
  rw [← hRoot]
  linear_combination (q : Int) * hGZ - (p : Int) * hMZ +
    (q : Int) * hDegGZ - (p : Int) * hDegMZ - hDsum

#print axioms weighted_root_deletion_identity

end Erdos151.Order67.Generalisation12.Luna
