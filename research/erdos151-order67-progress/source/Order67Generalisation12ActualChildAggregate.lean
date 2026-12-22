import Order67Generalisation12AggregateLuna
import Order67Generalisation12ActualLinkChild
import Order67Generalisation12ElementaryChildFloorLuna

/-! Connect the physical child choices to the G12 root-score aggregate. -/

namespace Erdos151.Order67.Generalisation12.Luna

open Finset SimpleGraph
open scoped BigOperators Classical

/-- For a graph in which every root has at least two marked neighbours, the physical child
constructor supplies a family of retained sets and residual-link bounds for the aggregate
root-score theorem.  The only remaining graph input is the recursive child potential floor. -/
theorem exists_actual_child_aggregate_nonneg
    {V : Type*} [Fintype V] [DecidableEq V]
    (L : LabelledGraph V) [DecidableRel L.graph.Adj]
    [DecidableRel L.forbidden.Adj]
    (h4 : L.graph.CliqueFree 4)
    (s : Nat) (hcap : ∀ A, Safe L A → A.card ≤ s) (hs : 5 ≤ s)
    (hh : ∀ v, 2 ≤ markedDegree L v)
    (floor : Nat → Int)
    (hChildFloor : ∀ (I : V → Finset V),
      (∀ v x, x ∈ I v → x ∈ L.graph.neighborFinset v) →
      (∀ v x, x ∈ I v → (markedGraph L).Adj v x) →
      ∀ v, floor (rootDeletionVertices L.graph v (I v)).card ≤
        scaledPotential 100 31
          (induceLabelled L (rootDeletionVertices L.graph v (I v)))) :
    ∃ (I : V → Finset V) (linkUpper : V → Nat),
      (∀ v x, x ∈ I v → x ∈ L.graph.neighborFinset v) ∧
      (∀ v x, x ∈ I v → (markedGraph L).Adj v x) ∧
      (∀ v,
        (L.graph.induce
          ((L.graph.neighborFinset v \ I v : Finset V) : Set V)).edgeFinset.card ≤
            linkUpper v) ∧
      0 ≤ ∑ v : V, g12RootScore200 L s floor linkUpper I v := by
  classical
  choose e F A hrest using fun v => actual_link_child L v h4 s hcap (hh v)
  let I : V → Finset V := fun v => (A v).map (e v)
  let linkUpper : V → Nat := fun v =>
    (L.graph.induce
      ((L.graph.neighborFinset v \ I v : Finset V) : Set V)).edgeFinset.card
  have hSelectedNeighbor : ∀ v x, x ∈ I v → x ∈ L.graph.neighborFinset v := by
    intro v x hx
    change x ∈ (A v).map (e v) at hx
    obtain ⟨i, _hi, rfl⟩ := mem_map.mp hx
    obtain ⟨hrow, _hsub, _htri, _hind, _hmax, _hledger, _htail, _horder, _hhigh, _hcap⟩ :=
      hrest v
    exact (L.graph.mem_neighborFinset v (e v i)).mpr
      ((hrow (e v i)).mpr ⟨i, rfl⟩).1
  have hSelectedMarked : ∀ v x, x ∈ I v → (markedGraph L).Adj v x := by
    intro v x hx
    change x ∈ (A v).map (e v) at hx
    obtain ⟨i, _hi, rfl⟩ := mem_map.mp hx
    obtain ⟨hrow, _hsub, _htri, _hind, _hmax, _hledger, _htail, _horder, _hhigh, _hcap⟩ :=
      hrest v
    exact (hrow (e v i)).mpr ⟨i, rfl⟩
  have hLink : ∀ v,
      (L.graph.induce
        ((L.graph.neighborFinset v \ I v : Finset V) : Set V)).edgeFinset.card ≤
          linkUpper v := fun _ => le_rfl
  refine ⟨I, linkUpper, hSelectedNeighbor, hSelectedMarked, hLink, ?_⟩
  exact sum_g12_root_score200_nonneg L s hs floor linkUpper I
    hSelectedNeighbor hSelectedMarked (hChildFloor I hSelectedNeighbor hSelectedMarked) hLink


/-- An elementary edge floor for a child gives the listed G12 potential floor at the same order. -/
theorem g12_potential_floor_of_edge_floor
    {V : Type*} [Fintype V] [DecidableEq V]
    (L : LabelledGraph V) [DecidableRel L.graph.Adj]
    [DecidableRel L.forbidden.Adj]
    (q : Nat) (hq : 53 ≤ q ∧ q ≤ 59)
    (hEdge : g12SufficientEdgeFloor q ≤ L.graph.edgeFinset.card) :
    g12ListedPotentialFloor q ≤ scaledPotential 100 31 L := by
  have hPotential := scaledPotential_100_31_ge_69_edge_floor L (g12SufficientEdgeFloor q) hEdge
  have hTable := g12_edge_thresholds_cover_listed_floors hq.1 hq.2
  linarith

/-- The physical-child bridge specialised to the listed G12 floors.  The remaining graph input
is now a concrete edge floor for each child order, not an opaque potential floor. -/
theorem exists_actual_child_aggregate_nonneg_of_edge_floors
    {V : Type*} [Fintype V] [DecidableEq V]
    (L : LabelledGraph V) [DecidableRel L.graph.Adj]
    [DecidableRel L.forbidden.Adj]
    (h4 : L.graph.CliqueFree 4)
    (s : Nat) (hcap : ∀ A, Safe L A → A.card ≤ s) (hs : 5 ≤ s)
    (hh : ∀ v, 2 ≤ markedDegree L v)
    (hEdgeFloor : ∀ (I : V → Finset V),
      (∀ v x, x ∈ I v → x ∈ L.graph.neighborFinset v) →
      (∀ v x, x ∈ I v → (markedGraph L).Adj v x) →
      ∀ v,
        53 ≤ (rootDeletionVertices L.graph v (I v)).card ∧
        (rootDeletionVertices L.graph v (I v)).card ≤ 59 ∧
        g12SufficientEdgeFloor (rootDeletionVertices L.graph v (I v)).card ≤
          (induceLabelled L (rootDeletionVertices L.graph v (I v))).graph.edgeFinset.card) :
    ∃ (I : V → Finset V) (linkUpper : V → Nat),
      (∀ v x, x ∈ I v → x ∈ L.graph.neighborFinset v) ∧
      (∀ v x, x ∈ I v → (markedGraph L).Adj v x) ∧
      (∀ v,
        (L.graph.induce
          ((L.graph.neighborFinset v \ I v : Finset V) : Set V)).edgeFinset.card ≤
            linkUpper v) ∧
      0 ≤ ∑ v : V, g12RootScore200 L s g12ListedPotentialFloor linkUpper I v := by
  apply exists_actual_child_aggregate_nonneg L h4 s hcap hs hh g12ListedPotentialFloor
  intro I hsel hmark v
  have hE := hEdgeFloor I hsel hmark v
  exact g12_potential_floor_of_edge_floor
    (induceLabelled L (rootDeletionVertices L.graph v (I v)))
    (rootDeletionVertices L.graph v (I v)).card ⟨hE.1, hE.2.1⟩ hE.2.2

#print axioms g12_potential_floor_of_edge_floor
#print axioms exists_actual_child_aggregate_nonneg_of_edge_floors
#print axioms exists_actual_child_aggregate_nonneg
end Erdos151.Order67.Generalisation12.Luna
