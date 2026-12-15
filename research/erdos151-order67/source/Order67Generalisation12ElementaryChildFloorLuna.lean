import Order67Generalisation12AggregateLuna

/-! Arithmetic and reachability interface for replacing the published G12 child floors by an
elementary high-cap-13 input. -/

namespace Erdos151.Order67.Generalisation12.Luna

open Finset SimpleGraph
open scoped Classical

/-- The child order is at least 55 once bare degree is at most ten and marked degree one is
excluded. The potentially problematic orders 53 and 54 require a pure root of degree 13 or 12. -/
theorem g12_child_order_ge_55_of_grade_cap10
    {d b h k : Nat} (hd : d ≤ 13) (hb : b ≤ 10) (hdb : d = b + h)
    (hzero : h = 0 → k = 0) (hone : h ≠ 1)
    (hk2 : 2 ≤ h → 1 ≤ k) (hk3 : 3 ≤ h → 2 ≤ k) :
    55 ≤ 66 - d + k := by
  by_cases h0 : h = 0
  · have hk : k = 0 := hzero h0
    subst k
    subst h
    omega
  · have hge2 : 2 ≤ h := by omega
    have hk : 1 ≤ k := hk2 hge2
    by_cases hd12 : d ≤ 11
    · omega
    · have hd12' : d = 12 ∨ d = 13 := by omega
      rcases hd12' with rfl | rfl
      · omega
      · have hge3 : 3 ≤ b + 3 := by omega
        have hk' : 2 ≤ k := by
          apply hk3
          omega
        omega

/-- Marked and forbidden edges partition the underlying edge set. -/
theorem graph_edges_eq_forbidden_add_marked
    {V : Type*} [Fintype V] [DecidableEq V]
    (L : LabelledGraph V) [DecidableRel L.graph.Adj]
    [DecidableRel L.forbidden.Adj] :
    L.graph.edgeFinset.card = L.forbidden.edgeFinset.card +
      (markedGraph L).edgeFinset.card := by
  classical
  have hUnion : L.graph.edgeFinset =
      L.forbidden.edgeFinset ∪ (markedGraph L).edgeFinset := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [SimpleGraph.mem_edgeFinset, Finset.mem_union]
      constructor
      · intro hxy
        by_cases hf : L.forbidden.Adj x y
        · exact Or.inl hf
        · exact Or.inr ⟨hxy, hf⟩
      · rintro (hf | hm)
        · exact L.forbidden_subgraph hf
        · exact hm.1
  have hDisjoint : Disjoint L.forbidden.edgeFinset (markedGraph L).edgeFinset := by
    apply Finset.disjoint_left.mpr
    intro e heF heM
    induction e using Sym2.inductionOn with
    | _ x y =>
      exact (SimpleGraph.mem_edgeFinset.mp heM).2 (SimpleGraph.mem_edgeFinset.mp heF)
  rw [hUnion, Finset.card_union_of_disjoint hDisjoint]

/-- For the G12 weights, the potential is exactly `69 e + 31 B`, where B is the number of
forbidden (bare) edges. This is sharper information than the generic `69 e` estimate. -/
theorem scaledPotential_100_31_eq_69_edges_add_31_forbidden
    {V : Type*} [Fintype V] [DecidableEq V]
    (L : LabelledGraph V) [DecidableRel L.graph.Adj]
    [DecidableRel L.forbidden.Adj] :
    scaledPotential 100 31 L =
      69 * (L.graph.edgeFinset.card : Int) +
        31 * (L.forbidden.edgeFinset.card : Int) := by
  unfold scaledPotential
  rw [graph_edges_eq_forbidden_add_marked L]
  push_cast
  ring

/-- A plain edge floor gives the following sufficient potential floor. -/
theorem scaledPotential_100_31_ge_69_edge_floor
    {V : Type*} [Fintype V] [DecidableEq V]
    (L : LabelledGraph V) [DecidableRel L.graph.Adj]
    [DecidableRel L.forbidden.Adj] (eMin : Nat)
    (hEdge : eMin ≤ L.graph.edgeFinset.card) :
    69 * (eMin : Int) ≤ scaledPotential 100 31 L := by
  rw [scaledPotential_100_31_eq_69_edges_add_31_forbidden L]
  have hCast : (eMin : Int) ≤ (L.graph.edgeFinset.card : Int) := by exact_mod_cast hEdge
  have hBare : 0 ≤ (L.forbidden.edgeFinset.card : Int) := by positivity
  nlinarith

/-- The forbidden-degree form of the G12 potential. It is the exact identity
`2P = 138e + 31 * sum(forbidden degrees)`, so an edge floor and a forbidden-degree floor can
be combined without first estimating the marked-edge count. -/
theorem scaledPotential_100_31_eq_edges_forbidden_degree_sum
    {V : Type*} [Fintype V] [DecidableEq V]
    (L : LabelledGraph V) [DecidableRel L.graph.Adj]
    [DecidableRel L.forbidden.Adj] :
    2 * scaledPotential 100 31 L =
      138 * (L.graph.edgeFinset.card : Int) +
        31 * (∑ x : V, (L.forbidden.degree x : Int)) := by
  rw [scaledPotential_100_31_eq_69_edges_add_31_forbidden L]
  have hDegree :
      (∑ x : V, (L.forbidden.degree x : Int)) =
        2 * (L.forbidden.edgeFinset.card : Int) := by
    exact_mod_cast L.forbidden.sum_degrees_eq_twice_card_edges
  rw [hDegree]
  ring

/-- Joint scalar input sufficient for a G12 potential floor. -/
theorem scaledPotential_100_31_ge_joint_edge_and_forbidden_degree_floors
    {V : Type*} [Fintype V] [DecidableEq V]
    (L : LabelledGraph V) [DecidableRel L.graph.Adj]
    [DecidableRel L.forbidden.Adj] (eMin bMin : Nat)
    (hEdge : eMin ≤ L.graph.edgeFinset.card)
    (hForbiddenDegree : bMin ≤ ∑ x : V, L.forbidden.degree x) :
    138 * (eMin : Int) + 31 * (bMin : Int) ≤
      2 * scaledPotential 100 31 L := by
  rw [scaledPotential_100_31_eq_edges_forbidden_degree_sum L]
  have hEdge' : (eMin : Int) ≤ (L.graph.edgeFinset.card : Int) := by
    exact_mod_cast hEdge
  have hForbiddenDegree' :
      (bMin : Int) ≤ (∑ x : V, (L.forbidden.degree x : Int)) := by
    exact_mod_cast hForbiddenDegree
  nlinarith

/-- G12's listed weighted floors at orders 53 through 59 and sufficient unweighted edge floors.
Orders 53 and 54 are retained here to show the scalar thresholds; the grade-cap-10 reachability
lemma rules them out for actual children with a nonzero marked link. -/
def g12ListedPotentialFloor : Nat → Int
  | 53 => 20521
  | 54 => 21718
  | 55 => 22932
  | 56 => 24184
  | 57 => 25522
  | 58 => 26967
  | 59 => 28471
  | _ => 0

def g12SufficientEdgeFloor : Nat → Nat
  | 53 => 298
  | 54 => 315
  | 55 => 333
  | 56 => 351
  | 57 => 370
  | 58 => 391
  | 59 => 413
  | _ => 0

theorem g12_edge_thresholds_cover_listed_floors {q : Nat} (hq : 53 ≤ q) (hq' : q ≤ 59) :
    g12ListedPotentialFloor q ≤ 69 * (g12SufficientEdgeFloor q : Int) := by
  interval_cases q <;> norm_num [g12ListedPotentialFloor, g12SufficientEdgeFloor]

#print axioms g12_child_order_ge_55_of_grade_cap10
#print axioms graph_edges_eq_forbidden_add_marked
#print axioms scaledPotential_100_31_eq_69_edges_add_31_forbidden
#print axioms scaledPotential_100_31_ge_69_edge_floor
#print axioms scaledPotential_100_31_eq_edges_forbidden_degree_sum
#print axioms scaledPotential_100_31_ge_joint_edge_and_forbidden_degree_floors
#print axioms g12_edge_thresholds_cover_listed_floors

end Erdos151.Order67.Generalisation12.Luna
