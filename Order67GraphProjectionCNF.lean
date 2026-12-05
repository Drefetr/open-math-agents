import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Sort
import Std.Sat.CNF

/-! A graph supplies a satisfying assignment for its projected forbidden-subgraph clauses. -/
namespace Erdos151.Order67

open Finset SimpleGraph Std.Sat

inductive ProjectedGraphEdge where
  | fixed (adjacent : Bool)
  | crossing (index : Nat)

def ProjectedGraphEdge.value (a : Nat → Bool) : ProjectedGraphEdge → Bool
  | .fixed b => b
  | .crossing v => a v

private def forbiddenEdgeClause (want : Bool) : List ProjectedGraphEdge → Option (CNF.Clause Nat)
  | [] => some []
  | .fixed b :: rest => if b = want then forbiddenEdgeClause want rest else none
  | .crossing v :: rest => (forbiddenEdgeClause want rest).map fun row => (v, !want) :: row

private theorem forbidden_edge_clause_true {want : Bool} {edges : List ProjectedGraphEdge}
    {a : Nat → Bool} {c : CNF.Clause Nat} (hClause : forbiddenEdgeClause want edges = some c)
    (hMiss : ∃ e ∈ edges, e.value a ≠ want) : CNF.Clause.eval a c = true := by
  induction edges generalizing c with
  | nil => simp at hMiss
  | cons edge rest ih =>
    obtain ⟨m, hm, hValue⟩ := hMiss
    cases edge with
    | fixed b =>
      by_cases hb : b = want
      · simp only [forbiddenEdgeClause, hb, if_true] at hClause
        rcases List.mem_cons.mp hm with rfl | hRest
        · exact (hValue hb).elim
        · exact ih hClause ⟨m, hRest, hValue⟩
      · simp [forbiddenEdgeClause, hb] at hClause
    | crossing v =>
      cases hTail : forbiddenEdgeClause want rest with
      | none => simp [forbiddenEdgeClause, hTail] at hClause
      | some tail =>
        simp only [forbiddenEdgeClause, hTail, Option.map_some, Option.some.injEq] at hClause
        subst c
        rcases List.mem_cons.mp hm with rfl | hRest
        · change a v ≠ want at hValue
          cases hv : a v <;> cases want <;> simp_all [CNF.Clause.eval]
        · have h := ih hTail ⟨m, hRest, hValue⟩
          change ((a v == !want) || CNF.Clause.eval a tail) = true
          rw [h, Bool.or_true]

private theorem forbidden_edge_clause_variables {want : Bool} {edges : List ProjectedGraphEdge}
    {c : CNF.Clause Nat} {l : Literal Nat} (hClause : forbiddenEdgeClause want edges = some c)
    (hl : l ∈ c) : ProjectedGraphEdge.crossing l.1 ∈ edges := by
  induction edges generalizing c with
  | nil => simp [forbiddenEdgeClause] at hClause; simp_all
  | cons edge rest ih =>
    cases edge with
    | fixed b =>
      by_cases hb : b = want
      · simp only [forbiddenEdgeClause, hb, if_true] at hClause
        exact List.mem_cons_of_mem _ (ih hClause hl)
      · simp [forbiddenEdgeClause, hb] at hClause
    | crossing v =>
      cases hTail : forbiddenEdgeClause want rest with
      | none => simp [forbiddenEdgeClause, hTail] at hClause
      | some tail =>
        simp only [forbiddenEdgeClause, hTail, Option.map_some, Option.some.injEq] at hClause
        subst c
        rcases List.mem_cons.mp hl with rfl | hRest
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih hTail hRest)

private def projectedVertices {n : Nat} (K : Finset (Fin n)) : List (Fin n) :=
  (List.finRange n).filter fun i => decide (i ∈ K)

private theorem mem_projected_vertices {n : Nat} {K : Finset (Fin n)} {i : Fin n} :
    i ∈ projectedVertices K ↔ i ∈ K := by
  simp [projectedVertices]

private def projectedPairs {n : Nat} (K : Finset (Fin n)) : List (Fin n × Fin n) :=
  let vertices := projectedVertices K
  vertices.flatMap fun i => (vertices.filter fun j => decide (i < j)).map fun j => (i, j)

private theorem projected_pairs_mem {n : Nat} {K : Finset (Fin n)} {i j : Fin n}
    (hi : i ∈ K) (hj : j ∈ K) (hij : i < j) : (i, j) ∈ projectedPairs K := by
  apply List.mem_flatMap.mpr
  refine ⟨i, mem_projected_vertices.mpr hi, List.mem_map.mpr ⟨j, ?_, rfl⟩⟩
  exact List.mem_filter.mpr ⟨mem_projected_vertices.mpr hj, decide_eq_true_eq.mpr hij⟩

def projectedForbiddenClauseList {n : Nat} (edge : Fin n → Fin n → ProjectedGraphEdge)
    (cases : List (Bool × Finset (Fin n))) : List (CNF.Clause Nat) :=
  cases.filterMap fun (want, K) =>
    if K.card = (if want then 4 else 5) then
      forbiddenEdgeClause want ((projectedPairs K).map fun pair => edge pair.1 pair.2)
    else none

def projectedForbiddenClauses {n : Nat} (edge : Fin n → Fin n → ProjectedGraphEdge)
    (cases : List (Bool × Finset (Fin n))) : CNF Nat :=
  ⟨(projectedForbiddenClauseList edge cases).toArray⟩

theorem projected_forbidden_clause_variable {n : Nat} {edge : Fin n → Fin n → ProjectedGraphEdge}
    {cases : List (Bool × Finset (Fin n))} {c : CNF.Clause Nat} {l : Literal Nat}
    (hc : c ∈ (projectedForbiddenClauses edge cases).clauses) (hl : l ∈ c) :
    ∃ i j, edge i j = .crossing l.1 := by
  simp only [projectedForbiddenClauses, projectedForbiddenClauseList, List.mem_toArray, List.mem_filterMap] at hc
  obtain ⟨⟨want, K⟩, _, hClause⟩ := hc
  change (if K.card = (if want then 4 else 5) then
      forbiddenEdgeClause want ((projectedPairs K).map fun pair => edge pair.1 pair.2) else none) = some c at hClause
  by_cases hCard : K.card = (if want then 4 else 5)
  · rw [if_pos hCard] at hClause
    obtain ⟨⟨i, j⟩, _, h⟩ := List.mem_map.mp (forbidden_edge_clause_variables hClause hl)
    exact ⟨i, j, h⟩
  · rw [if_neg hCard] at hClause
    contradiction

theorem projected_forbidden_clauses_sat {n : Nat} {G : SimpleGraph (Fin n)}
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (edge : Fin n → Fin n → ProjectedGraphEdge) (a : Nat → Bool)
    (hFit : ∀ i j, i < j → (G.Adj i j ↔ (edge i j).value a = true))
    (cases : List (Bool × Finset (Fin n))) : (projectedForbiddenClauses edge cases).Sat a := by
  unfold CNF.Sat CNF.eval
  rw [Array.all_eq_true_iff_forall_mem]
  intro c hc
  simp only [projectedForbiddenClauses, projectedForbiddenClauseList, List.mem_toArray, List.mem_filterMap] at hc
  obtain ⟨⟨want, K⟩, _, hClause⟩ := hc
  change (if K.card = (if want then 4 else 5) then
      forbiddenEdgeClause want ((projectedPairs K).map fun pair => edge pair.1 pair.2) else none) = some c at hClause
  by_cases hCard : K.card = (if want then 4 else 5)
  · rw [if_pos hCard] at hClause
    refine forbidden_edge_clause_true hClause ?_
    by_contra! hAll
    have hPair (i j : Fin n) (hi : i ∈ K) (hj : j ∈ K) (hij : i < j) :
        (edge i j).value a = want := by
      exact hAll _ (List.mem_map.mpr ⟨(i, j), projected_pairs_mem hi hj hij, rfl⟩)
    have hRel (i j : Fin n) (hi : i ∈ K) (hj : j ∈ K) (hne : i ≠ j) :
        G.Adj i j ↔ want = true := by
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · rw [hFit i j hlt, hPair i j hi hj hlt]
      · rw [G.adj_comm i j, hFit j i hlt, hPair j i hj hi hlt]
    cases want with
    | false =>
      apply hGc K
      refine ⟨?_, hCard⟩
      intro i hi j hj hne
      exact (G.compl_adj i j).mpr ⟨hne, fun h => Bool.false_ne_true ((hRel i j hi hj hne).mp h)⟩
    | true =>
      apply hG K
      refine ⟨?_, hCard⟩
      intro i hi j hj hne
      exact (hRel i j hi hj hne).mpr rfl
  · simp [hCard] at hClause

end Erdos151.Order67
