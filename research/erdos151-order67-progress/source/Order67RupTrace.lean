import Std.Sat.CNF

/-! Check a reverse-unit-propagation proof one clause at a time. -/
namespace Erdos151.Order67

open Std.Sat

private def opposite (l : Literal Nat) : Literal Nat := (l.1, !l.2)

private def rupRemaining (units : List (Literal Nat)) (clause : CNF.Clause Nat) : CNF.Clause Nat :=
  clause.filter fun l => !(units.contains (opposite l))

private def rupHintsCheck (units : List (Literal Nat)) : List (CNF.Clause Nat) → Bool
  | [] => false
  | c :: rest =>
    match rupRemaining units c with
    | [] => true
    | [l] => rupHintsCheck (l :: units) rest
    | _ => false

private theorem eval_clause_iff_exists {a : Nat → Bool} {c : CNF.Clause Nat} :
    CNF.Clause.eval a c = true ↔ ∃ l ∈ c, a l.1 = l.2 := by
  simp [CNF.Clause.eval, List.any_eq_true]

private theorem rup_remaining_satisfied {a : Nat → Bool} {units : List (Literal Nat)} {c : CNF.Clause Nat}
    (hUnits : ∀ l ∈ units, a l.1 = l.2) (hSat : CNF.Clause.eval a c = true) :
    ∃ l ∈ rupRemaining units c, a l.1 = l.2 := by
  obtain ⟨l, hl, hv⟩ := eval_clause_iff_exists.mp hSat
  refine ⟨l, List.mem_filter.mpr ⟨hl, ?_⟩, hv⟩
  have hMiss : opposite l ∉ units := by
    intro hm
    have ho := hUnits (opposite l) hm
    change a l.1 = !l.2 at ho
    rw [hv] at ho
    simp at ho
  simp [hMiss]

private theorem rup_hints_sound {a : Nat → Bool} (hints : List (CNF.Clause Nat))
    (hHints : ∀ c ∈ hints, CNF.Clause.eval a c = true) (units : List (Literal Nat))
    (hUnits : ∀ l ∈ units, a l.1 = l.2) (hCheck : rupHintsCheck units hints = true) : False := by
  induction hints generalizing units with
  | nil => simp [rupHintsCheck] at hCheck
  | cons c rest ih =>
    have h := rup_remaining_satisfied hUnits (hHints c List.mem_cons_self)
    unfold rupHintsCheck at hCheck
    split at hCheck
    · rename_i hEmpty
      rw [hEmpty] at h
      simp at h
    · rename_i l hSingleton
      rw [hSingleton] at h
      have hl : a l.1 = l.2 := by simpa using h
      exact ih (fun r hr => hHints r (List.mem_cons_of_mem _ hr)) _
        (fun p hp => (List.mem_cons.mp hp).elim (fun e => e.symm ▸ hl) (hUnits p)) hCheck
    · contradiction

def rupClauseCheck (clause : CNF.Clause Nat) (hints : List (CNF.Clause Nat)) : Bool :=
  rupHintsCheck (clause.map opposite) hints

theorem rup_clause_check_sound {a : Nat → Bool} {clause : CNF.Clause Nat} {hints : List (CNF.Clause Nat)}
    (hHints : ∀ c ∈ hints, CNF.Clause.eval a c = true)
    (hCheck : rupClauseCheck clause hints = true) : CNF.Clause.eval a clause = true := by
  by_cases hFalse : CNF.Clause.eval a clause = true
  · exact hFalse
  exfalso
  refine rup_hints_sound hints hHints (clause.map opposite) ?_ hCheck
  intro l hl
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl
  have h : a p.1 ≠ p.2 := fun he => hFalse (eval_clause_iff_exists.mpr ⟨p, hp, he⟩)
  change a p.1 = !p.2
  cases ha : a p.1 <;> cases hp' : p.2 <;> simp_all

structure RupStep where
  clause : CNF.Clause Nat
  references : List Nat

/-- The initial clauses come first, followed by earlier newly derived clauses. -/
private def rupLookup (formula : CNF Nat) (proof : Array RupStep) (i reference : Nat) : Option (CNF.Clause Nat) :=
  if reference < formula.clauses.size then formula.clauses[reference]?
  else if reference - formula.clauses.size < i then
    (proof[reference - formula.clauses.size]?).map RupStep.clause
  else none

def rupStepCheck (formula : CNF Nat) (proof : Array RupStep) (i : Nat) : Bool :=
  match proof[i]? with
  | none => false
  | some step =>
    match step.references.mapM (rupLookup formula proof i) with
    | none => false
    | some hints => rupClauseCheck step.clause hints

private theorem mem_of_mem_map_option {α β : Type} {f : α → Option β} {keys : List α} {values : List β}
    (hMap : keys.mapM f = some values) {value : β} (hValue : value ∈ values) :
    ∃ key ∈ keys, f key = some value := by
  induction keys generalizing values with
  | nil => simp_all
  | cons key rest ih =>
    cases hKey : f key with
    | none => simp [hKey] at hMap
    | some head =>
      cases hRest : rest.mapM f with
      | none => simp [hKey, hRest] at hMap
      | some tail =>
        have hEq : head :: tail = values := by simpa [hKey, hRest] using hMap
        subst values
        rcases List.mem_cons.mp hValue with rfl | hMem
        · exact ⟨key, List.mem_cons_self, hKey⟩
        · obtain ⟨k, hk, hValue⟩ := ih hRest hMem
          exact ⟨k, List.mem_cons_of_mem _ hk, hValue⟩

private theorem rup_lookup_satisfied {formula : CNF Nat} {proof : Array RupStep} {a : Nat → Bool}
    {i reference : Nat} {clause : CNF.Clause Nat} (hInitial : ∀ c ∈ formula.clauses, CNF.Clause.eval a c = true)
    (hEarlier : ∀ k < i, ∀ h : k < proof.size, CNF.Clause.eval a proof[k].clause = true)
    (hLookup : rupLookup formula proof i reference = some clause) : CNF.Clause.eval a clause = true := by
  unfold rupLookup at hLookup
  split at hLookup
  · rename_i hRef
    rw [Array.getElem?_eq_getElem hRef] at hLookup
    obtain rfl := Option.some.inj hLookup
    exact hInitial _ (Array.getElem_mem _)
  · split at hLookup
    · rename_i hRef
      cases hStep : proof[reference - formula.clauses.size]? with
      | none => simp [hStep] at hLookup
      | some step =>
        obtain ⟨hIdx, hStepEq⟩ := Array.getElem?_eq_some_iff.mp hStep
        have hEval := hEarlier _ hRef hIdx
        rw [hStepEq] at hEval
        have hEq : step.clause = clause := by simpa [hStep] using hLookup
        exact hEq ▸ hEval
    · contradiction

private theorem rup_step_satisfied {formula : CNF Nat} {proof : Array RupStep} {a : Nat → Bool}
    (hInitial : ∀ c ∈ formula.clauses, CNF.Clause.eval a c = true)
    (hProof : ∀ i < proof.size, rupStepCheck formula proof i = true) :
    ∀ i (hi : i < proof.size), CNF.Clause.eval a proof[i].clause = true := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have h := hProof i hi
    unfold rupStepCheck at h
    rw [Array.getElem?_eq_getElem hi] at h
    cases hHints : proof[i].references.mapM (rupLookup formula proof i) with
    | none => simp [hHints] at h
    | some hints =>
      have hCheck : rupClauseCheck proof[i].clause hints = true := by simpa [hHints] using h
      apply rup_clause_check_sound (hCheck := hCheck)
      intro clause hClause
      obtain ⟨reference, _, hLookup⟩ := mem_of_mem_map_option hHints hClause
      exact rup_lookup_satisfied hInitial (fun k hk hSize => ih k hk hSize) hLookup

theorem rup_trace_unsat {formula : CNF Nat} {proof : Array RupStep}
    (hProof : ∀ i < proof.size, rupStepCheck formula proof i = true)
    (i : Nat) (hi : i < proof.size) (hEmpty : proof[i].clause = []) : formula.Unsat := by
  intro a
  cases hSat : CNF.eval a formula with
  | false => rfl
  | true =>
    exfalso
    have hInitial : ∀ c ∈ formula.clauses, CNF.Clause.eval a c = true :=
      Array.all_eq_true_iff_forall_mem.mp hSat
    have h := rup_step_satisfied hInitial hProof i hi
    simp [hEmpty, CNF.Clause.eval] at h

end Erdos151.Order67
