import Order67SequentialBatch
import Std.Tactic.BVDecide.LRAT

/-! LRAT refutation of the semantic incidence blueprint. -/

namespace Erdos151.Order67

open Std.Sat Std.Tactic.BVDecide.LRAT

/-- Translate the positive DIMACS identifiers to the checker's zero-based IDs. -/
def zeroIndexed (f : CNF Nat) : CNF Nat :=
  ⟨f.clauses.map (List.map fun l => (l.1 - 1, l.2))⟩

theorem zeroIndexed_sat (f : CNF Nat) (assignment : Nat → Bool)
    (hPos : ∀ c ∈ f.clauses, ∀ l ∈ c, 0 < l.1)
    (hSat : f.Sat assignment) : (zeroIndexed f).Sat (fun v => assignment (v + 1)) := by
  unfold CNF.Sat CNF.eval at hSat ⊢
  rw [Array.all_eq_true_iff_forall_mem] at hSat ⊢
  intro c hc
  change c ∈ f.clauses.map (List.map fun l => (l.1 - 1, l.2)) at hc
  obtain ⟨row, hRow, rfl⟩ := Array.mem_map.mp hc
  have hTrue := hSat row hRow
  simp only [CNF.Clause.eval, List.any_eq_true] at hTrue ⊢
  obtain ⟨l, hLit, hValue⟩ := hTrue
  refine ⟨(l.1 - 1, l.2), List.mem_map_of_mem hLit, ?_⟩
  change (assignment (l.1 - 1 + 1) == l.2) = true
  rw [Nat.sub_add_cancel (hPos row hRow l hLit : 1 ≤ l.1)]
  exact hValue

/-- A checked LRAT trace excludes any primary assignment satisfying both the
plain clauses and the signed, guarded cardinality conditions. -/
theorem no_incidence_blueprint_model_of_lrat
    (plain : CNF Nat) (requests : List SequentialRequest) (base : Nat)
    (trace : Array IntAction)
    (hPlainVars : ∀ c ∈ plain.clauses, ∀ l ∈ c, l.1 ≤ base)
    (hPrimary : ∀ r ∈ requests, r.primary base)
    (hPlainPos : ∀ c ∈ plain.clauses, ∀ l ∈ c, 0 < l.1)
    (hRequestPos : ∀ r ∈ requests, r.positive)
    (hCheck : check trace (zeroIndexed (plainAndSequential plain requests base))) :
    ¬ ∃ assignment, plain.Sat assignment ∧ ∀ r ∈ requests, r.valid assignment := by
  rintro ⟨assignment, hPlain, hValid⟩
  obtain ⟨extended, _, hSat⟩ :=
    plainAndSequential_sat plain requests base base assignment le_rfl hPlain hPlainVars
      hPrimary hValid
  have hIndexed := zeroIndexed_sat (plainAndSequential plain requests base) extended
    (fun _ hc _ hl => plainAndSequential_vars_pos plain requests base hPlainPos hRequestPos hc hl)
    hSat
  have hUnsat := check_sound trace _ hCheck (fun v => extended (v + 1))
  simp [CNF.Sat, hUnsat] at hIndexed

end Erdos151.Order67
