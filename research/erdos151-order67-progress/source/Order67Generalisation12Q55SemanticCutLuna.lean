import Order67Generalisation12ElementaryChildFloorLuna
import Order67Generalisation12Q55ProfileLuna
import Order67Generalisation12Q55TwoCoordinateCutLuna

/-! Semantic graph adapter for the two-coordinate q=55 floor. -/

namespace Erdos151.Order67.Generalisation12.Luna

open Finset SimpleGraph
open scoped BigOperators Classical

/-- Under safe cap 12, every forbidden degree is at most 12: a vertex's forbidden
neighborhood is an independent, hence safe, set. -/
theorem forbidden_degree_le_of_safe_cap12
    {V : Type*} [Fintype V] [DecidableEq V]
    (L : LabelledGraph V) [DecidableRel L.graph.Adj]
    [DecidableRel L.forbidden.Adj]
    (hCap : ∀ A : Finset V, Safe L A → A.card ≤ 12) (v : V) :
    L.forbidden.degree v ≤ 12 := by
  classical
  let N := L.forbidden.neighborFinset v
  have hNoAdj (x y : V) (hx : x ∈ N) (hy : y ∈ N) : ¬ L.graph.Adj x y := by
    intro hxy
    have hvx : L.forbidden.Adj v x := (L.forbidden.mem_neighborFinset v x).mp hx
    have hvy : L.forbidden.Adj v y := (L.forbidden.mem_neighborFinset v y).mp hy
    have hCommon : L.graph.Adj y v ∧ L.graph.Adj y x := by
      exact ⟨(L.forbidden_subgraph hvy).symm, hxy.symm⟩
    exact L.forbidden_no_triangle hvx y hCommon
  have hSafe : Safe L N := by
    constructor
    · intro a ha b hb c hc hTri
      exact hNoAdj a b ha hb hTri.1
    · intro a ha b hb hForbidden
      exact hNoAdj a b ha hb (L.forbidden_subgraph hForbidden)
  have hN := hCap N hSafe
  simpa [N, L.forbidden.card_neighborFinset_eq_degree] using hN

/-- A 55-vertex child with safe cap 12 and at most twelve high vertices has at most
179 forbidden edges. Low vertices contribute at most five each; high vertices contribute
at most twelve each. -/
theorem q55_forbidden_edge_count_le179
    {V : Type*} [Fintype V] [DecidableEq V]
    (L : LabelledGraph V) [DecidableRel L.graph.Adj]
    [DecidableRel L.forbidden.Adj]
    (hOrder : Fintype.card V = 55)
    (hCap : ∀ A : Finset V, Safe L A → A.card ≤ 12)
    (hHigh : highCount L ≤ 12) :
    L.forbidden.edgeFinset.card ≤ 179 := by
  classical
  let H := highVertices L
  have hHcard : H.card = highCount L := by simp [H, highCount]
  have hDegCap (x : V) : L.forbidden.degree x ≤ 12 :=
    forbidden_degree_le_of_safe_cap12 L hCap x
  have hPoint (x : V) : L.forbidden.degree x ≤ 5 + if x ∈ H then 7 else 0 := by
    by_cases hx : x ∈ H
    · have hxHigh : 6 ≤ L.forbidden.degree x := by
        simpa [H, highVertices] using hx
      simp [hx]
      have h12 := hDegCap x
      omega
    · have hLow : L.forbidden.degree x ≤ 5 := by
        by_contra h
        have : 6 ≤ L.forbidden.degree x := by omega
        exact hx (by simp [H, highVertices, this])
      simp [hx, hLow]
  have hSum : (∑ x : V, L.forbidden.degree x) ≤ 359 := by
    calc
      (∑ x : V, L.forbidden.degree x) ≤
          ∑ x : V, (5 + if x ∈ H then 7 else 0) := Finset.sum_le_sum fun x _ => hPoint x
      _ = 55 * 5 + H.card * 7 := by
        simp [Finset.sum_add_distrib, hOrder]
      _ ≤ 55 * 5 + 12 * 7 := by rw [hHcard]; omega
      _ = 359 := by norm_num
  have hDegreeSum := L.forbidden.sum_degrees_eq_twice_card_edges
  omega

private theorem scaledPotential_100_30_eq_edge_marked
    {V : Type*} [Fintype V] [DecidableEq V]
    (L : LabelledGraph V) [DecidableRel L.graph.Adj]
    [DecidableRel L.forbidden.Adj] :
    scaledPotential 100 30 L =
      (100 : Int) * (L.graph.edgeFinset.card : Int) -
        30 * ((markedGraph L).edgeFinset.card : Int) := by
  unfold scaledPotential
  ring

private theorem scaledPotential_100_35_eq_edge_marked
    {V : Type*} [Fintype V] [DecidableEq V]
    (L : LabelledGraph V) [DecidableRel L.graph.Adj]
    [DecidableRel L.forbidden.Adj] :
    scaledPotential 100 35 L =
      (100 : Int) * (L.graph.edgeFinset.card : Int) -
        35 * ((markedGraph L).edgeFinset.card : Int) := by
  unfold scaledPotential
  ring

/-- The exact graph-level q=55 implication. The two affine coordinates are explicit premises;
the theorem supplies the missing integer projection from their smaller child-table inputs. -/
theorem q55_semantic_floor_of_two_coordinates
    {V : Type*} [Fintype V] [DecidableEq V]
    (L : LabelledGraph V) [DecidableRel L.graph.Adj]
    [DecidableRel L.forbidden.Adj]
    (hOrder : Fintype.card V = 55)
    (hCap : ∀ A : Finset V, Safe L A → A.card ≤ 12)
    (hHigh : highCount L ≤ 12)
    (h30 : (22001 : Int) ≤ scaledPotential 100 30 L)
    (h35 : (21410 : Int) ≤ scaledPotential 100 35 L) :
    (21897 : Int) ≤ scaledPotential 100 31 L := by
  let e := L.graph.edgeFinset.card
  let m := (markedGraph L).edgeFinset.card
  have hPartition := graph_edges_eq_forbidden_add_marked L
  have hMarked : m ≤ e := by dsimp [m, e]; omega
  have hBare : e - m ≤ 179 := by
    have hF := q55_forbidden_edge_count_le179 L hOrder hCap hHigh
    dsimp [e, m]
    omega
  have h30' : 22001 ≤ 100 * e - 30 * m := by
    have hInt : (22001 : Int) ≤
        (100 : Int) * (e : Int) - 30 * (m : Int) := by
      simpa [e, m, scaledPotential_100_30_eq_edge_marked] using h30
    omega
  have h35' : 21410 ≤ 100 * e - 35 * m := by
    have hInt : (21410 : Int) ≤
        (100 : Int) * (e : Int) - 35 * (m : Int) := by
      simpa [e, m, scaledPotential_100_35_eq_edge_marked] using h35
    omega
  have hNat := q55_floor_from_two_affine_rows hMarked hBare h30' h35'
  have hsub : 31 * m ≤ 100 * e := by omega
  have hGoal : (21897 : Int) ≤
      (100 : Int) * (e : Int) - 31 * (m : Int) := by
    have hCast : ((100 * e - 31 * m : Nat) : Int) =
        (100 : Int) * (e : Int) - 31 * (m : Int) := by
      rw [Nat.cast_sub hsub]
      push_cast
      ring
    rw [← hCast]
    exact_mod_cast hNat
  have hId : scaledPotential 100 31 L =
      (100 : Int) * (e : Int) - 31 * (m : Int) := by
    dsimp [e, m]
    unfold scaledPotential
    ring
  rw [hId]
  exact hGoal

/-- Deletion-level caller for the graph hypotheses behind the q=55 adapter. The parent
safe cap supplies the child's safe cap; the checked q55 root profile makes the deleted root
high, supplying the child's high-count cap. Only the two lower-order affine coordinates and
the actual child order remain as inputs. -/
theorem q55_deletion_semantic_floor_of_two_coordinates
    {V : Type*} [Fintype V] [DecidableEq V]
    (L : LabelledGraph V) [DecidableRel L.graph.Adj]
    [DecidableRel L.forbidden.Adj]
    (v : V) (I : Finset V)
    (hParentSafe : ∀ A : Finset V, Safe L A → A.card ≤ 13)
    (hParentHigh : highCount L ≤ 13)
    (hIneigh : I ⊆ L.graph.neighborFinset v)
    (hIind : L.graph.IsIndepSet (I : Set V))
    (hIrootMarked : ∀ x ∈ I, (markedGraph L).Adj v x)
    (b d h k : Nat)
    (hForbidden : L.forbidden.degree v = b)
    (hd : d ≤ 13) (hb : b ≤ 10) (hdb : d = b + h)
    (hzero : h = 0 → k = 0) (hone : h ≠ 1)
    (hk2 : 2 ≤ h → 1 ≤ k) (hk3 : 3 ≤ h → 2 ≤ k)
    (hLinkOne : k ≤ 1 → h ≤ 2) (hLinkTwo : k ≤ 2 → h ≤ 5)
    (hOrderProfile : 66 - d + k = 55)
    (hChildOrder : Fintype.card {x // x ∈ rootDeletionVertices L.graph v I} = 55)
    (h30 : (22001 : Int) ≤
      scaledPotential 100 30 (induceLabelled L (rootDeletionVertices L.graph v I)))
    (h35 : (21410 : Int) ≤
      scaledPotential 100 35 (induceLabelled L (rootDeletionVertices L.graph v I))) :
    (21897 : Int) ≤
      scaledPotential 100 31 (induceLabelled L (rootDeletionVertices L.graph v I)) := by
  let C := induceLabelled L (rootDeletionVertices L.graph v I)
  have hSafeC : ∀ A : Finset {x // x ∈ rootDeletionVertices L.graph v I},
      Safe C A → A.card ≤ 12 := by
    intro A hA
    have hChild := root_deletion_child_safe_cap L 13 hParentSafe v I
      hIneigh hIind hIrootMarked A hA
    omega
  have hHighC : highCount C ≤ 12 := by
    exact q55_root_deletion_child_high_cap12 L v I b d h k
      hForbidden hIneigh hd hb hdb hzero hone hk2 hk3 hLinkOne hLinkTwo
      hOrderProfile hParentHigh
  have hOrderC : Fintype.card {x // x ∈ rootDeletionVertices L.graph v I} = 55 := hChildOrder
  exact q55_semantic_floor_of_two_coordinates C hOrderC hSafeC hHighC h30 h35

#print axioms forbidden_degree_le_of_safe_cap12
#print axioms q55_forbidden_edge_count_le179
#print axioms q55_semantic_floor_of_two_coordinates
#print axioms q55_deletion_semantic_floor_of_two_coordinates

end Erdos151.Order67.Generalisation12.Luna
