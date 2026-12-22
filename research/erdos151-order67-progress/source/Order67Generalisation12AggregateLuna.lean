import Order67Generalisation12NeighborFormLuna
import Order67Generalisation12SelectionBudgetLuna
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Summing the unpruned G12 deletion ledger under explicit child potential floors. -/

namespace Erdos151.Order67.Generalisation12.Luna

open Finset SimpleGraph
open scoped BigOperators Classical

/-- A vertex contributes its scaled deficit to each of its marked-neighbor selections. -/
def g12Cost100 {V : Type*} [Fintype V] [DecidableEq V]
    (L : LabelledGraph V) [DecidableRel L.graph.Adj]
    [DecidableRel L.forbidden.Adj] (s : Nat) (x : V) : Int :=
  max 0 (scaledDegreeDeficit 100 31 L x + 31 * ((s : Int) - 5) - 100 * s)

/-- The twice-scaled local score in equation (3), in hundredth-potential units. -/
noncomputable def g12RootScore200 {V : Type*} [Fintype V] [DecidableEq V]
    (L : LabelledGraph V) [DecidableRel L.graph.Adj]
    [DecidableRel L.forbidden.Adj]
    (s : Nat) (floor : Nat → Int) (linkUpper : V → Nat)
    (I : V → Finset V) (v : V) : Int :=
  ((Fintype.card V : Int) - 2 * L.graph.degree v) *
      scaledDegreeDeficit 100 31 L v -
    2 * floor (rootDeletionVertices L.graph v (I v)).card +
    (138 * (s : Int) + 172) * (I v).card +
    138 * linkUpper v +
    2 * markedDegree L v * g12Cost100 L s v

/-- The rooted-neighborhood incidence sum can be counted at the other endpoint. -/
theorem sum_neighbor_deficit_eq_degree_weighted_sum
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : V → Int) :
    (∑ v : V, ∑ x ∈ G.neighborFinset v, D x) =
      ∑ x : V, (G.degree x : Int) * D x := by
  classical
  have hN (v : V) : G.neighborFinset v = univ.filter (G.Adj v) := by
    ext x
    simp [G.mem_neighborFinset]
  calc
    _ = ∑ v : V, ∑ x : V, if G.Adj v x then D x else 0 := by
      apply sum_congr rfl
      intro v hv
      rw [hN v, Finset.sum_filter]
    _ = ∑ x : V, ∑ v : V, if G.Adj v x then D x else 0 := Finset.sum_comm
    _ = ∑ x : V, ∑ v ∈ G.neighborFinset x, D x := by
      apply sum_congr rfl
      intro x hx
      rw [hN x, Finset.sum_filter]
      simp only [G.adj_comm]
    _ = ∑ x : V, (G.degree x : Int) * D x := by
      apply sum_congr rfl
      intro x hx
      rw [← G.card_neighborFinset_eq_degree]
      simp [Finset.sum_const, nsmul_eq_mul]

#print axioms sum_neighbor_deficit_eq_degree_weighted_sum

/-- The total scaled degree deficit is twice the graph potential. -/
theorem sum_scaled_degree_deficit_eq_twice_potential
    {V : Type*} [Fintype V] [DecidableEq V]
    (L : LabelledGraph V) [DecidableRel L.graph.Adj]
    [DecidableRel L.forbidden.Adj] :
    (∑ x : V, scaledDegreeDeficit 100 31 L x) =
      2 * scaledPotential 100 31 L := by
  classical
  let M := markedGraph L
  have hMark (x : V) : markedDegree L x = M.degree x :=
    markedDegree_eq_markedGraph_degree L x
  have hGdeg : (∑ x : V, L.graph.degree x : Int) =
      2 * (L.graph.edgeFinset.card : Int) := by
    exact_mod_cast L.graph.sum_degrees_eq_twice_card_edges
  have hMdeg : (∑ x : V, M.degree x : Int) =
      2 * (M.edgeFinset.card : Int) := by
    exact_mod_cast M.sum_degrees_eq_twice_card_edges
  calc
    _ = 100 * (∑ x : V, L.graph.degree x : Int) -
          31 * (∑ x : V, M.degree x : Int) := by
      simp [scaledDegreeDeficit, hMark, Finset.sum_sub_distrib, Finset.mul_sum]
    _ = 2 * ((100 : Int) * L.graph.edgeFinset.card -
          31 * M.edgeFinset.card) := by rw [hGdeg, hMdeg]; ring
    _ = 2 * scaledPotential 100 31 L := by rfl

#print axioms sum_scaled_degree_deficit_eq_twice_potential

/-- Summing the nonnegative root scores follows from the unpruned deletion identity, explicit
child potential floors, an upper bound on the residual link, and the marked-neighbor selection
budget. No graph-shape premise is built into this aggregate lemma. -/
theorem sum_g12_root_score200_nonneg
    {V : Type*} [Fintype V] [DecidableEq V]
    (L : LabelledGraph V) [DecidableRel L.graph.Adj]
    [DecidableRel L.forbidden.Adj]
    (s : Nat) (hs : 5 ≤ s) (floor : Nat → Int) (linkUpper : V → Nat)
    (I : V → Finset V)
    (hSelectedNeighbor : ∀ v x, x ∈ I v → x ∈ L.graph.neighborFinset v)
    (hSelectedMarked : ∀ v x, x ∈ I v → (markedGraph L).Adj v x)
    (hChildFloor : ∀ v,
      floor (rootDeletionVertices L.graph v (I v)).card ≤
        scaledPotential 100 31
          (induceLabelled L (rootDeletionVertices L.graph v (I v))))
    (hLink : ∀ v,
      (L.graph.induce
        ((L.graph.neighborFinset v \ I v : Finset V) : Set V)).edgeFinset.card ≤ linkUpper v) :
    0 ≤ ∑ v : V, g12RootScore200 L s floor linkUpper I v := by
  classical
  let D : V → Int := scaledDegreeDeficit 100 31 L
  let T : V → Finset V := fun v => L.graph.neighborFinset v \ I v
  let N : V → Finset V := fun v => L.graph.neighborFinset v
  let childOrder : V → Nat := fun v =>
    (rootDeletionVertices L.graph v (I v)).card
  let tailEdges : V → Nat := fun v =>
    (L.graph.induce (T v : Set V)).edgeFinset.card
  let localBase : V → Int := fun v =>
    scaledPotential 100 31 L - (∑ x ∈ N v, D x) +
      (∑ x ∈ I v, (D x - 69)) + 69 * tailEdges v - floor (childOrder v)
  let costN : V → Nat := fun x => (g12Cost100 L s x).toNat
  have hCostCast (x : V) : (costN x : Int) = g12Cost100 L s x := by
    simp [costN, g12Cost100, Int.toNat_of_nonneg (le_max_left _ _)]
  have hLocal (v : V) : 0 ≤ localBase v := by
    have hEq := weighted_root_deletion_identity_all_neighbors
      L 100 31 (by decide) v (I v)
      (hSelectedNeighbor v) (hSelectedMarked v)
    have hFloorV := hChildFloor v
    have hBaseEq : localBase v =
        scaledPotential 100 31 (induceLabelled L (rootDeletionVertices L.graph v (I v))) -
          floor (childOrder v) := by
      dsimp [localBase, N, T, childOrder, D, tailEdges]
      rw [hEq]
      ring
    rw [hBaseEq]
    exact sub_nonneg.mpr hFloorV
  have hLocalSum : 0 ≤ ∑ v : V, localBase v := by
    exact sum_nonneg fun v hv => hLocal v
  have hDefSum := sum_scaled_degree_deficit_eq_twice_potential L
  have hNeighborSum := sum_neighbor_deficit_eq_degree_weighted_sum L.graph D
  have hSelectionNat := sum_root_selected_cost_le_marked_degree
    L I costN hSelectedMarked
  have hSelection :
      (∑ v : V, ∑ x ∈ I v, g12Cost100 L s x) ≤
        ∑ x : V, markedDegree L x * g12Cost100 L s x := by
    have hCast :
        (∑ v : V, ∑ x ∈ I v, (costN x : Int)) ≤
          ∑ x : V, (markedDegree L x : Int) * costN x := by
      exact_mod_cast hSelectionNat
    simpa only [hCostCast] using hCast
  have hPointwise (x : V) :
      D x - 69 ≤ (69 * (s : Int) + 86) + g12Cost100 L s x := by
    have hmax : D x + 31 * ((s : Int) - 5) - 100 * s ≤ g12Cost100 L s x :=
      le_max_right _ _
    dsimp [D, g12Cost100] at hmax ⊢
    linarith
  have hSelectedUpper :
      (∑ v : V, ∑ x ∈ I v, (D x - 69)) ≤
        (69 * (s : Int) + 86) * (∑ v : V, (I v).card) +
          ∑ x : V, markedDegree L x * g12Cost100 L s x := by
    have hLocalUpper (v : V) :
        (∑ x ∈ I v, (D x - 69)) ≤
          (69 * (s : Int) + 86) * (I v).card +
            ∑ x ∈ I v, g12Cost100 L s x := by
      calc
        _ ≤ ∑ x ∈ I v, ((69 * (s : Int) + 86) + g12Cost100 L s x) :=
          sum_le_sum fun x hx => hPointwise x
        _ = _ := by
          simp [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          ring
    calc
      _ ≤ ∑ v : V, ((69 * (s : Int) + 86) * (I v).card +
            ∑ x ∈ I v, g12Cost100 L s x) := sum_le_sum fun v hv => hLocalUpper v
      _ = (69 * (s : Int) + 86) * (∑ v : V, (I v).card) +
            ∑ v : V, ∑ x ∈ I v, g12Cost100 L s x := by
        simp [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const]
      _ ≤ _ := by linarith [hSelection]
  have hTailUpper : (∑ v : V, (tailEdges v : Int)) ≤
      ∑ v : V, (linkUpper v : Int) := by
    exact sum_le_sum fun v hv => by exact_mod_cast hLink v
  have hRaw :
      0 ≤ (∑ x : V, ((Fintype.card V : Int) - 2 * L.graph.degree x) * D x) -
        2 * (∑ v : V, floor (childOrder v)) +
        2 * (∑ v : V, ∑ x ∈ I v, (D x - 69)) +
        138 * (∑ v : V, (tailEdges v : Int)) := by
    have hPConst : (∑ v : V, scaledPotential 100 31 L) =
        (Fintype.card V : Int) * scaledPotential 100 31 L := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have hDefD : (∑ x : V, D x) = 2 * scaledPotential 100 31 L := by
      simpa [D] using hDefSum
    have hPtoD : 2 * ((Fintype.card V : Int) * scaledPotential 100 31 L) =
        (Fintype.card V : Int) * (∑ x : V, D x) := by
      calc
        _ = (Fintype.card V : Int) * (2 * scaledPotential 100 31 L) := by ring
        _ = _ := by rw [← hDefD]
    have hRawExpand :
        (∑ x : V, ((Fintype.card V : Int) - 2 * L.graph.degree x) * D x) =
          (Fintype.card V : Int) * (∑ x : V, D x) -
            2 * (∑ x : V, (L.graph.degree x : Int) * D x) := by
      simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      ring
    have hTailScale :
        2 * (∑ v : V, (69 : Int) * tailEdges v) =
          ∑ v : V, (tailEdges v : Int) * 138 := by
      rw [← Finset.mul_sum, ← Finset.sum_mul]
      ring
    have hFloorScale : 2 * (∑ v : V, floor (childOrder v)) =
        ∑ v : V, 2 * floor (childOrder v) := by
      rw [Finset.mul_sum]
    have hEq :
        2 * (∑ v : V, localBase v) =
          (∑ x : V, ((Fintype.card V : Int) - 2 * L.graph.degree x) * D x) -
            2 * (∑ v : V, floor (childOrder v)) +
            2 * (∑ v : V, ∑ x ∈ I v, (D x - 69)) +
            138 * (∑ v : V, (tailEdges v : Int)) := by
      simp_rw [localBase, N, D]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      rw [hPConst, hNeighborSum]
      simp only [Int.mul_sub, Int.mul_add]
      rw [hPtoD]
      rw [hRawExpand]
      rw [hTailScale]
      rw [hFloorScale]
      ring
    rw [← hEq]
    exact mul_nonneg (by norm_num) hLocalSum
  have hScoreUpper :
      (∑ x : V, ((Fintype.card V : Int) - 2 * L.graph.degree x) * D x) -
        2 * (∑ v : V, floor (childOrder v)) +
        2 * (∑ v : V, ∑ x ∈ I v, (D x - 69)) +
        138 * (∑ v : V, (tailEdges v : Int)) ≤
      ∑ v : V, g12RootScore200 L s floor linkUpper I v := by
    have hScoreExpand :
        (∑ v : V, g12RootScore200 L s floor linkUpper I v) =
          (∑ x : V, ((Fintype.card V : Int) - 2 * L.graph.degree x) * D x) -
            2 * (∑ v : V, floor (childOrder v)) +
            (138 * (s : Int) + 172) * (∑ v : V, (I v).card) +
            138 * (∑ v : V, (linkUpper v : Int)) +
            2 * (∑ x : V, markedDegree L x * g12Cost100 L s x) := by
      simp [g12RootScore200, D, childOrder, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, Finset.mul_sum]
      ring
    rw [hScoreExpand]
    have hSel2 := mul_le_mul_of_nonneg_left hSelectedUpper (by norm_num : (0 : Int) ≤ 2)
    have hLink138 := mul_le_mul_of_nonneg_left hTailUpper (by norm_num : (0 : Int) ≤ 138)
    linarith
  exact hRaw.trans hScoreUpper

#print axioms sum_g12_root_score200_nonneg

end Erdos151.Order67.Generalisation12.Luna
