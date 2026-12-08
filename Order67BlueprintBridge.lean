import Order67GraphProjectionCNF
import Order67SequentialLRAT

/-!
# Blueprint bridge: ambient graphs to sequential LRAT replay

`Order67GraphProjectionCNF` turns an ambient graph into a satisfying assignment
for the projected forbidden-subgraph clauses.  `Order67SequentialLRAT` refutes a
plain formula together with a list of signed sequential cardinality requests.
This module composes the two so that a finite `(h, α, marks)` incidence case is
reduced to a single decidable metadata check and one LRAT trace check.
-/

namespace Erdos151.Order67

open Std.Sat Std.Tactic.BVDecide.LRAT

/-- The four blueprint side conditions consumed by the LRAT soundness theorem. -/
abbrev BlueprintMeta (plain : CNF Nat) (requests : List SequentialRequest) (base : Nat) : Prop :=
  (∀ c ∈ plain.clauses, ∀ l ∈ c, l.1 ≤ base) ∧
  (∀ r ∈ requests, r.primary base) ∧
  (∀ c ∈ plain.clauses, ∀ l ∈ c, 0 < l.1) ∧
  (∀ r ∈ requests, r.positive)

/-- A kernel `decide` check certifies all four blueprint side conditions at once.
The `Decidable` argument is synthesized for the concrete blueprint of a finite
incidence case. -/
theorem blueprintMeta_of_decide (plain : CNF Nat) (requests : List SequentialRequest)
    (base : Nat) [Decidable (BlueprintMeta plain requests base)]
    (h : decide (BlueprintMeta plain requests base) = true) :
    BlueprintMeta plain requests base :=
  of_decide_eq_true h

/-- An ambient graph satisfying the projected clause formula cannot also satisfy
the sequential requests when a checked LRAT trace refutes the combined formula.
The graph enters only through its projection fit and the primary assignment. -/
theorem graph_blueprint_lrat_excludes {n : Nat} {G : SimpleGraph (Fin n)}
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (edge : Fin n → Fin n → ProjectedGraphEdge) (a : Nat → Bool)
    (hFit : ∀ i j, i < j → (G.Adj i j ↔ (edge i j).value a = true))
    (cases : List (Bool × Finset (Fin n)))
    (requests : List SequentialRequest) (base : Nat) (trace : Array IntAction)
    [Decidable (BlueprintMeta (projectedForbiddenClauses edge cases) requests base)]
    (hMeta : decide (BlueprintMeta (projectedForbiddenClauses edge cases) requests base) = true)
    (hCheck : check trace
      (zeroIndexed (plainAndSequential (projectedForbiddenClauses edge cases) requests base)))
    (hValid : ∀ r ∈ requests, r.valid a) : False := by
  obtain ⟨hPlainVars, hPrimary, hPlainPos, hRequestPos⟩ :=
    blueprintMeta_of_decide _ _ _ hMeta
  exact no_incidence_blueprint_model_of_lrat
    (projectedForbiddenClauses edge cases) requests base trace
    hPlainVars hPrimary hPlainPos hRequestPos hCheck
    ⟨a, projected_forbidden_clauses_sat hG hGc edge a hFit cases, hValid⟩

/-- The same bridge with the metadata left as four explicit hypotheses, for
callers that discharge them by specialized lemmas rather than one `decide`. -/
theorem graph_blueprint_lrat_excludes_explicit {n : Nat} {G : SimpleGraph (Fin n)}
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (edge : Fin n → Fin n → ProjectedGraphEdge) (a : Nat → Bool)
    (hFit : ∀ i j, i < j → (G.Adj i j ↔ (edge i j).value a = true))
    (cases : List (Bool × Finset (Fin n)))
    (requests : List SequentialRequest) (base : Nat) (trace : Array IntAction)
    (hPlainVars : ∀ c ∈ (projectedForbiddenClauses edge cases).clauses, ∀ l ∈ c, l.1 ≤ base)
    (hPrimary : ∀ r ∈ requests, r.primary base)
    (hPlainPos : ∀ c ∈ (projectedForbiddenClauses edge cases).clauses, ∀ l ∈ c, 0 < l.1)
    (hRequestPos : ∀ r ∈ requests, r.positive)
    (hCheck : check trace
      (zeroIndexed (plainAndSequential (projectedForbiddenClauses edge cases) requests base)))
    (hValid : ∀ r ∈ requests, r.valid a) : False :=
  no_incidence_blueprint_model_of_lrat (projectedForbiddenClauses edge cases) requests base trace
    hPlainVars hPrimary hPlainPos hRequestPos hCheck
    ⟨a, projected_forbidden_clauses_sat hG hGc edge a hFit cases, hValid⟩

end Erdos151.Order67
