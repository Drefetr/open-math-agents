import Order67SequentialCNF
import Lean.Elab.Tactic.Omega

/-! Numbered sequential counters composed in the exported clause order. -/

namespace Erdos151.Order67

open Std.Sat

structure SequentialRequest where
  input : List (Literal Nat)
  bound : Nat
  guard : Option (Literal Nat)

/-- Guard clauses by prepending the negation of the signed guard literal. -/
def guardedSequential (req : SequentialRequest) (base : Nat) : CNF Nat :=
  let cs := (sequentialDimacsAtMost req.input req.bound base).clauses
  match req.guard with
  | none => ⟨cs⟩
  | some g => ⟨cs.map (fun c => (g.1, !g.2) :: c)⟩

/-- Concatenation preserves request order and reserves a disjoint interval
of numbered fresh variables for each counter. -/
def sequentialBatch : List SequentialRequest → Nat → CNF Nat
  | [], _ => ⟨#[]⟩
  | r :: rs, base =>
    ⟨(guardedSequential r base).clauses ++
      (sequentialBatch rs (base + sequentialFresh r.input.length r.bound)).clauses⟩

/-- Every input and optional guard refers to an original primary variable. -/
def SequentialRequest.primary (r : SequentialRequest) (base : Nat) : Prop :=
  (∀ l ∈ r.input, l.1 ≤ base) ∧
    (∀ g, r.guard = some g → g.1 ≤ base)

/-- Each input and optional guard has a positive DIMACS ID. -/
def SequentialRequest.positive (r : SequentialRequest) : Prop :=
  (∀ l ∈ r.input, 0 < l.1) ∧
    (∀ g, r.guard = some g → 0 < g.1)

/-- The signed guard, when true, activates the positional at-most bound. -/
def SequentialRequest.valid (r : SequentialRequest) (assignment : Nat → Bool) : Prop :=
  (∀ g, r.guard = some g → literalValue assignment g = true →
    r.input.countP (literalValue assignment) ≤ r.bound) ∧
  (r.guard = none → r.input.countP (literalValue assignment) ≤ r.bound)

private theorem clause_has_true {assignment : Nat → Bool} {c : CNF.Clause Nat}
    {l : Literal Nat} (hl : l ∈ c) (ht : literalValue assignment l = true) :
    CNF.Clause.eval assignment c = true := by
  simpa [CNF.Clause.eval, List.any_eq_true, literalValue] using
    (show ∃ l ∈ c, literalValue assignment l = true from ⟨l, hl, ht⟩)

private theorem guarded_of_counter {req : SequentialRequest} {base : Nat}
    {assignment : Nat → Bool} (h : (sequentialDimacsAtMost req.input req.bound base).Sat assignment) :
    (guardedSequential req base).Sat assignment := by
  cases hg : req.guard with
  | none => simpa [guardedSequential, hg] using h
  | some g =>
    unfold CNF.Sat CNF.eval at h ⊢
    rw [Array.all_eq_true_iff_forall_mem] at h ⊢
    intro c hc
    simp only [guardedSequential, hg, Array.mem_map] at hc
    obtain ⟨row, hrow, rfl⟩ := hc
    have hh := h row hrow
    simp only [CNF.Clause.eval, List.any_eq_true] at hh
    obtain ⟨l, hl, ht⟩ := hh
    apply clause_has_true (l := l) (by simp [hl])
    exact ht

private theorem guarded_of_inactive {req : SequentialRequest} {base : Nat}
    {assignment : Nat → Bool} {g : Literal Nat} (hg : req.guard = some g)
    (hFalse : literalValue assignment g = false) :
    (guardedSequential req base).Sat assignment := by
  unfold CNF.Sat CNF.eval
  rw [Array.all_eq_true_iff_forall_mem]
  intro c hc
  simp only [guardedSequential, hg, Array.mem_map] at hc
  obtain ⟨row, _, rfl⟩ := hc
  apply clause_has_true (l := (g.1, !g.2)) (by simp)
  obtain ⟨v, sign⟩ := g
  cases sign <;> cases hv : assignment v <;> simp_all [literalValue]

/-- One guarded request can be satisfied while preserving all variables
through `base`; when the guard is false no counter solution is required. -/
theorem guardedSequential_sat (assignment : Nat → Bool) (req : SequentialRequest)
    (base : Nat) (hPrimary : req.primary base) (hValid : req.valid assignment) :
    ∃ extended : Nat → Bool, (∀ v ≤ base, extended v = assignment v) ∧
      (guardedSequential req base).Sat extended := by
  cases hg : req.guard with
  | none =>
    obtain ⟨extended, heq, hsat⟩ := sequentialDimacsAtMost_sat assignment req.input req.bound
      base hPrimary.1 (hValid.2 hg)
    exact ⟨extended, heq, guarded_of_counter hsat⟩
  | some g =>
    cases hv : literalValue assignment g with
    | false => exact ⟨assignment, fun _ _ => rfl, guarded_of_inactive hg hv⟩
    | true =>
      obtain ⟨extended, heq, hsat⟩ := sequentialDimacsAtMost_sat assignment req.input req.bound
        base hPrimary.1 (hValid.1 g hg hv)
      exact ⟨extended, heq, guarded_of_counter hsat⟩

/-- Guarding introduces no variables beyond the primary and fresh blocks. -/
theorem guardedSequential_vars_le (req : SequentialRequest) (base : Nat)
    (hPrimary : req.primary base) {c : CNF.Clause Nat}
    (hc : c ∈ (guardedSequential req base).clauses) {l : Literal Nat} (hl : l ∈ c) :
    l.1 ≤ base + sequentialFresh req.input.length req.bound := by
  cases hg : req.guard with
  | none =>
    apply sequentialDimacsAtMost_vars_le req.input req.bound base hPrimary.1
    · simpa [guardedSequential, hg] using hc
    · exact hl
  | some g =>
    simp only [guardedSequential, hg, Array.mem_map] at hc
    obtain ⟨row, hrow, rfl⟩ := hc
    simp only [List.mem_cons] at hl
    rcases hl with rfl | hl
    · have hh := hPrimary.2 g hg
      simp only
      omega
    · exact sequentialDimacsAtMost_vars_le req.input req.bound base hPrimary.1 hrow hl

theorem guardedSequential_vars_pos (req : SequentialRequest) (base : Nat)
    (hPos : req.positive) {c : CNF.Clause Nat}
    (hc : c ∈ (guardedSequential req base).clauses) {l : Literal Nat} (hl : l ∈ c) :
    0 < l.1 := by
  cases hg : req.guard with
  | none =>
    apply sequentialDimacsAtMost_vars_pos req.input req.bound base hPos.1
    · simpa [guardedSequential, hg] using hc
    · exact hl
  | some g =>
    simp only [guardedSequential, hg, Array.mem_map] at hc
    obtain ⟨row, hrow, rfl⟩ := hc
    rcases List.mem_cons.mp hl with rfl | hTail
    · exact hPos.2 g hg
    · exact sequentialDimacsAtMost_vars_pos req.input req.bound base hPos.1 hrow hTail

theorem sequentialBatch_vars_pos (requests : List SequentialRequest) (base : Nat)
    (hPos : ∀ r ∈ requests, r.positive) {c : CNF.Clause Nat}
    (hc : c ∈ (sequentialBatch requests base).clauses) {l : Literal Nat} (hl : l ∈ c) :
    0 < l.1 := by
  induction requests generalizing base with
  | nil => simp [sequentialBatch] at hc
  | cons r rs ih =>
    simp only [sequentialBatch, Array.mem_append] at hc
    rcases hc with hc | hc
    · exact guardedSequential_vars_pos r base (hPos r (by simp)) hc hl
    · exact ih _ (fun q hq => hPos q (by simp [hq])) hc

private theorem sat_of_agree {f : CNF Nat} {a b : Nat → Bool} {top : Nat}
    (hSat : f.Sat a)
    (hVars : ∀ c ∈ f.clauses, ∀ l ∈ c, l.1 ≤ top)
    (hAgree : ∀ v ≤ top, b v = a v) : f.Sat b := by
  unfold CNF.Sat CNF.eval at hSat ⊢
  rw [Array.all_eq_true_iff_forall_mem] at hSat ⊢
  intro c hc
  have ht := hSat c hc
  simp only [CNF.Clause.eval, List.any_eq_true] at ht
  obtain ⟨l, hl, hTrue⟩ := ht
  apply clause_has_true (l := l) hl
  change (b l.1 == l.2) = true
  rw [hAgree l.1 (hVars c hc l hl)]
  exact hTrue

private theorem countP_agree (xs : List (Literal Nat)) (p q : Literal Nat → Bool)
    (h : ∀ l ∈ xs, p l = q l) : xs.countP p = xs.countP q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ l ∈ xs, p l = q l := by
      intro l hl
      exact h l (by simp [hl])
    simp only [List.countP_cons, hx, ih ht]

private theorem request_valid_of_agree (req : SequentialRequest) {base : Nat}
    {a b : Nat → Bool} (hPrimary : req.primary base)
    (hAgree : ∀ v ≤ base, b v = a v) (hValid : req.valid a) : req.valid b := by
  have hLit (l : Literal Nat) (hl : l ∈ req.input) :
      literalValue b l = literalValue a l := by
    unfold literalValue
    rw [hAgree l.1 (hPrimary.1 l hl)]
  have hCount : req.input.countP (literalValue b) = req.input.countP (literalValue a) := by
    exact countP_agree req.input (literalValue b) (literalValue a) hLit
  constructor
  · intro g hg ht
    have hgv : literalValue b g = literalValue a g := by
      unfold literalValue
      rw [hAgree g.1 (hPrimary.2 g hg)]
    rw [hCount]
    exact hValid.1 g hg (hgv ▸ ht)
  · intro hg
    rw [hCount]
    exact hValid.2 hg

/-- Every valid list of numbered, optionally guarded counters can be
simultaneously satisfied by an extension of the primary assignment. -/
theorem sequentialBatch_sat (requests : List SequentialRequest) (origin base : Nat)
    (assignment : Nat → Bool) (hBase : origin ≤ base)
    (hPrimary : ∀ r ∈ requests, r.primary origin)
    (hValid : ∀ r ∈ requests, r.valid assignment) :
    ∃ extended : Nat → Bool, (∀ v ≤ base, extended v = assignment v) ∧
      (sequentialBatch requests base).Sat extended := by
  induction requests generalizing base assignment with
  | nil =>
    refine ⟨assignment, fun _ _ => rfl, ?_⟩
    simp [sequentialBatch, CNF.Sat, CNF.eval]
  | cons r rs ih =>
    have hrPrimary : r.primary origin := hPrimary r (by simp)
    have hrBase : r.primary base := by
      constructor
      · intro l hl; exact Nat.le_trans (hrPrimary.1 l hl) hBase
      · intro g hg; exact Nat.le_trans (hrPrimary.2 g hg) hBase
    obtain ⟨middle, hMiddle, hHead⟩ := guardedSequential_sat assignment r base hrBase
      (hValid r (by simp))
    have hTailPrimary : ∀ q ∈ rs, q.primary origin := by
      intro q hq
      exact hPrimary q (by simp [hq])
    have hTailValid : ∀ q ∈ rs, q.valid middle := by
      intro q hq
      apply request_valid_of_agree q (hTailPrimary q hq) ?_ (hValid q (by simp [hq]))
      intro v hv
      exact hMiddle v (Nat.le_trans hv hBase)
    obtain ⟨extended, hExtended, hTail⟩ := ih (base + sequentialFresh r.input.length r.bound)
      middle (by omega) hTailPrimary hTailValid
    refine ⟨extended, ?_, ?_⟩
    · intro v hv
      rw [hExtended v (by omega), hMiddle v hv]
    · have hHead' : (guardedSequential r base).Sat extended := by
        apply sat_of_agree hHead
        · intro c hc l hl
          exact guardedSequential_vars_le r base hrBase hc hl
        · exact hExtended
      unfold CNF.Sat CNF.eval at hHead' hTail ⊢
      rw [Array.all_eq_true_iff_forall_mem] at hHead' hTail ⊢
      intro c hc
      simp only [sequentialBatch, Array.mem_append] at hc
      rcases hc with hc | hc
      · exact hHead' c hc
      · exact hTail c hc

/-- Append the numbered counter clauses after existing plain clauses. -/
def plainAndSequential (plain : CNF Nat) (requests : List SequentialRequest)
    (base : Nat) : CNF Nat :=
  ⟨plain.clauses ++ (sequentialBatch requests base).clauses⟩

theorem plainAndSequential_vars_pos (plain : CNF Nat) (requests : List SequentialRequest)
    (base : Nat) (hPlain : ∀ c ∈ plain.clauses, ∀ l ∈ c, 0 < l.1)
    (hRequests : ∀ r ∈ requests, r.positive) {c : CNF.Clause Nat}
    (hc : c ∈ (plainAndSequential plain requests base).clauses) {l : Literal Nat} (hl : l ∈ c) :
    0 < l.1 := by
  simp only [plainAndSequential, Array.mem_append] at hc
  rcases hc with hc | hc
  · exact hPlain c hc l hl
  · exact sequentialBatch_vars_pos requests base hRequests hc hl

/-- Existing clauses over the primary variables remain true in the batch
extension, and precede all generated clauses in the exported formula. -/
theorem plainAndSequential_sat (plain : CNF Nat) (requests : List SequentialRequest)
    (origin base : Nat) (assignment : Nat → Bool) (hBase : origin ≤ base)
    (hPlain : plain.Sat assignment)
    (hPlainVars : ∀ c ∈ plain.clauses, ∀ l ∈ c, l.1 ≤ origin)
    (hPrimary : ∀ r ∈ requests, r.primary origin)
    (hValid : ∀ r ∈ requests, r.valid assignment) :
    ∃ extended : Nat → Bool, (∀ v ≤ base, extended v = assignment v) ∧
      (plainAndSequential plain requests base).Sat extended := by
  obtain ⟨extended, hExtended, hBatch⟩ :=
    sequentialBatch_sat requests origin base assignment hBase hPrimary hValid
  have hPlain' : plain.Sat extended := by
    apply sat_of_agree hPlain hPlainVars
    intro v hv
    exact hExtended v (Nat.le_trans hv hBase)
  refine ⟨extended, hExtended, ?_⟩
  unfold CNF.Sat CNF.eval at hPlain' hBatch ⊢
  rw [Array.all_eq_true_iff_forall_mem] at hPlain' hBatch ⊢
  intro c hc
  simp only [plainAndSequential, Array.mem_append] at hc
  rcases hc with hc | hc
  · exact hPlain' c hc
  · exact hBatch c hc

end Erdos151.Order67
