import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! A hereditary labelled-graph model for the G12 deletion argument. -/

namespace Erdos151.Order67.Generalisation12.Luna

open Finset SimpleGraph
open scoped BigOperators Classical

/-- A forbidden edge is an underlying edge that lies in no triangle. -/
structure LabelledGraph (V : Type*) where
  graph : SimpleGraph V
  forbidden : SimpleGraph V
  forbidden_subgraph : ∀ ⦃x y⦄, forbidden.Adj x y → graph.Adj x y
  forbidden_no_triangle : ∀ ⦃x y⦄, forbidden.Adj x y →
    ∀ z, ¬ (graph.Adj z x ∧ graph.Adj z y)

/-- Edges outside the forbidden graph carry the marked label. -/
def markedGraph {V : Type*} (L : LabelledGraph V) : SimpleGraph V where
  Adj x y := L.graph.Adj x y ∧ ¬ L.forbidden.Adj x y
  symm.symm := by
    rintro x y ⟨hxy, hnot⟩
    exact ⟨hxy.symm, fun hyx => hnot hyx.symm⟩
  loopless.irrefl := by
    intro x h
    exact L.graph.irrefl h.1

/-- A safe set avoids forbidden edges and triangles. -/
def Safe {V : Type*} (L : LabelledGraph V) (A : Finset V) : Prop :=
  (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A,
    ¬ (L.graph.Adj a b ∧ L.graph.Adj a c ∧ L.graph.Adj b c)) ∧
  (∀ a ∈ A, ∀ b ∈ A, ¬ L.forbidden.Adj a b)

/-- The marked degree, counted among the underlying graph's neighbors. -/
def markedDegree {V : Type*} [Fintype V] [DecidableEq V]
    (L : LabelledGraph V) [DecidableRel L.graph.Adj] [DecidableRel L.forbidden.Adj]
    (x : V) : Nat :=
  (L.graph.neighborFinset x).filter (fun y => ¬ L.forbidden.Adj x y) |>.card

/-- The high vertices are those of forbidden degree at least six. -/
def highVertices {V : Type*} [Fintype V] [DecidableEq V]
    (L : LabelledGraph V) [DecidableRel L.forbidden.Adj] : Finset V :=
  univ.filter fun x => 6 ≤ L.forbidden.degree x

def highCount {V : Type*} [Fintype V] [DecidableEq V]
    (L : LabelledGraph V) [DecidableRel L.forbidden.Adj] : Nat :=
  (highVertices L).card

/-- Restriction inherits both labels and the forbidden-edge condition. -/
def induceLabelled {V : Type*} [DecidableEq V] (L : LabelledGraph V)
    (A : Finset V) : LabelledGraph {x // x ∈ A} where
  graph := L.graph.induce (A : Set V)
  forbidden := L.forbidden.induce (A : Set V)
  forbidden_subgraph := by
    intro x y hxy
    exact L.forbidden_subgraph hxy
  forbidden_no_triangle := by
    intro x y hxy z hz
    apply L.forbidden_no_triangle hxy z.1
    exact hz

/-- A child safe set lifts to a safe set in the parent with the inherited labels. -/
theorem safe_induced_lift {V : Type*} [DecidableEq V] (L : LabelledGraph V)
    (A : Finset V) (T : Finset {x // x ∈ A})
    (hT : Safe (induceLabelled L A) T) : Safe L (T.map (Function.Embedding.subtype _)) := by
  constructor
  · intro a ha b hb c hc hTriangle
    obtain ⟨a', ha', rfl⟩ := mem_map.mp ha
    obtain ⟨b', hb', rfl⟩ := mem_map.mp hb
    obtain ⟨c', hc', rfl⟩ := mem_map.mp hc
    exact hT.1 a' ha' b' hb' c' hc' hTriangle
  · intro a ha b hb hForbidden
    obtain ⟨a', ha', rfl⟩ := mem_map.mp ha
    obtain ⟨b', hb', rfl⟩ := mem_map.mp hb
    exact hT.2 a' ha' b' hb' hForbidden

/-- Forbidden degree cannot increase under induced restriction. -/
theorem forbidden_degree_le_of_induce {V : Type*} [Fintype V] [DecidableEq V]
    (L : LabelledGraph V) [DecidableRel L.forbidden.Adj]
    (A : Finset V) (x : {x // x ∈ A}) :
    (induceLabelled L A).forbidden.degree x ≤ L.forbidden.degree x.1 := by
  classical
  rw [← (induceLabelled L A).forbidden.card_neighborFinset_eq_degree,
    ← L.forbidden.card_neighborFinset_eq_degree]
  have hsub :
      (((induceLabelled L A).forbidden.neighborFinset x).map
        (Function.Embedding.subtype _)) ⊆ L.forbidden.neighborFinset x.1 := by
    intro y hy
    obtain ⟨y', hy', rfl⟩ := mem_map.mp hy
    have hAdj : (induceLabelled L A).forbidden.Adj x y' :=
      ((induceLabelled L A).forbidden.mem_neighborFinset x y').mp hy'
    change L.forbidden.Adj x.1 y'.1 at hAdj
    exact (L.forbidden.mem_neighborFinset x.1 y'.1).mpr hAdj
  have hcard := card_le_card hsub
  simpa using hcard

/-- Restriction followed by inherited labels cannot increase the high count. -/
theorem highCount_induce_le {V : Type*} [Fintype V] [DecidableEq V]
    (L : LabelledGraph V) [DecidableRel L.forbidden.Adj]
    (A : Finset V) :
    highCount (induceLabelled L A) ≤ highCount L := by
  classical
  let e : {x // x ∈ A} ↪ V := Function.Embedding.subtype _
  let H := (highVertices (induceLabelled L A)).map e
  have hH : H ⊆ highVertices L := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
    simp only [highVertices, mem_filter, mem_univ, true_and] at hy ⊢
    exact hy.trans (forbidden_degree_le_of_induce L A y)
  calc
    highCount (induceLabelled L A) = H.card := by simp [highCount, H, e]
    _ ≤ (highVertices L).card := card_le_card hH
    _ = highCount L := by rfl

#print axioms safe_induced_lift
#print axioms forbidden_degree_le_of_induce
#print axioms highCount_induce_le

end Erdos151.Order67.Generalisation12.Luna
