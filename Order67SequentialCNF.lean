import Mathlib.Data.List.Count
import Mathlib.Data.List.TakeDrop
import Std.Sat.CNF
import Order67SequentialIds

/-! The sequential at-most encoding used by the order-67 incidence replays. -/

namespace Erdos151.Order67

open Std.Sat

/-- An input may occur several times, with either sign. Each position contributes
its value to the count. -/
def literalValue {α : Type} (assignment : α → Bool) (lit : Literal α) : Bool :=
  assignment lit.1 == lit.2

abbrev SequentialVar := Sum Nat (Nat × Nat)

private def negInput (lit : Literal Nat) : Literal SequentialVar :=
  (.inl lit.1, !lit.2)

private def counter (column level : Nat) (sign : Bool) : Literal SequentialVar :=
  (.inr (column, level), sign)

private def inputAt (input : List (Literal Nat)) (i : Nat) : Literal Nat :=
  input[i]?.getD (0, false)

private def counterStep (input : List (Literal Nat)) (column level : Nat) :
    CNF.Clause SequentialVar :=
  [negInput (inputAt input (column + level))] ++
    (if level = 0 then [] else [counter column (level - 1) false]) ++
    [counter column level true]

private def counterCarry (column level : Nat) : CNF.Clause SequentialVar :=
  [counter column level false, counter (column + 1) level true]

private def counterOverflow (input : List (Literal Nat)) (bound column : Nat) :
    CNF.Clause SequentialVar :=
  [negInput (inputAt input (column + bound)), counter column (bound - 1) false]

private def counterColumn (input : List (Literal Nat)) (bound column : Nat) :
    List (CNF.Clause SequentialVar) :=
  ((List.range bound).flatMap fun level =>
    counterStep input column level ::
      if column + 1 < input.length - bound then [counterCarry column level] else []) ++
    [counterOverflow input bound column]

/-- The optimized sequential counter, with typed coordinates for the auxiliary
variables. The boundary cases agree with the exported encoder. -/
def sequentialAtMost (input : List (Literal Nat)) (bound : Nat) : CNF SequentialVar :=
  ⟨(if input.length ≤ bound then []
    else if bound = 0 then input.map fun lit => [negInput lit]
    else if bound + 1 = input.length then [input.map negInput]
    else (List.range (input.length - bound)).flatMap (counterColumn input bound)).toArray⟩

private def prefixCount (assignment : Nat → Bool) (input : List (Literal Nat)) (i : Nat) : Nat :=
  (input.take i).countP (literalValue assignment)

/-- The counter in column a at level j records whether the first a+j+1
inputs contain at least j+1 true literals. -/
def sequentialWitness (assignment : Nat → Bool) (input : List (Literal Nat)) :
    SequentialVar → Bool
  | .inl v => assignment v
  | .inr (a, j) => decide (j + 1 ≤ prefixCount assignment input (a + j + 1))

private theorem negInput_true {assignment : Nat → Bool} {input : List (Literal Nat)}
    {lit : Literal Nat} (h : literalValue assignment lit = false) :
    literalValue (sequentialWitness assignment input) (negInput lit) = true := by
  obtain ⟨v, sign⟩ := lit
  cases sign <;> cases hv : assignment v <;> simp_all [negInput, literalValue, sequentialWitness]

private theorem counter_pos {assignment : Nat → Bool} {input : List (Literal Nat)}
    {a j : Nat} (h : j + 1 ≤ prefixCount assignment input (a + j + 1)) :
    literalValue (sequentialWitness assignment input) (counter a j true) = true := by
  simp [counter, literalValue, sequentialWitness, h]

private theorem counter_neg {assignment : Nat → Bool} {input : List (Literal Nat)}
    {a j : Nat} (h : ¬ j + 1 ≤ prefixCount assignment input (a + j + 1)) :
    literalValue (sequentialWitness assignment input) (counter a j false) = true := by
  simp [counter, literalValue, sequentialWitness, h]

private theorem prefixCount_succ (assignment : Nat → Bool) (input : List (Literal Nat))
    (i : Nat) (hi : i < input.length) :
    prefixCount assignment input (i + 1) = prefixCount assignment input i +
      (if literalValue assignment (inputAt input i) then 1 else 0) := by
  unfold prefixCount
  rw [← List.take_concat_get' input i hi, List.countP_append]
  simp [inputAt, hi]

private theorem prefixCount_le (assignment : Nat → Bool) (input : List (Literal Nat))
    (i : Nat) : prefixCount assignment input i ≤ input.countP (literalValue assignment) :=
  (List.take_sublist i input).countP_le

private theorem clause_true_of_mem {α : Type} {assignment : α → Bool} {c : CNF.Clause α}
    {lit : Literal α} (hMem : lit ∈ c) (hValue : literalValue assignment lit = true) :
    CNF.Clause.eval assignment c = true := by
  simpa [CNF.Clause.eval, List.any_eq_true, literalValue] using
    (show ∃ l ∈ c, literalValue assignment l = true from ⟨lit, hMem, hValue⟩)

private theorem counterStep_sat (assignment : Nat → Bool) (input : List (Literal Nat))
    (a j : Nat) (hi : a + j < input.length) :
    CNF.Clause.eval (sequentialWitness assignment input) (counterStep input a j) = true := by
  cases hx : literalValue assignment (inputAt input (a + j)) with
  | false =>
    apply clause_true_of_mem (lit := negInput (inputAt input (a + j)))
    · simp [counterStep]
    · exact negInput_true hx
  | true =>
    have hNext := prefixCount_succ assignment input (a + j) hi
    simp [hx] at hNext
    by_cases hOld : j ≤ prefixCount assignment input (a + j)
    · apply clause_true_of_mem (lit := counter a j true)
      · simp [counterStep]
      · exact counter_pos (by omega)
    · have hj : j ≠ 0 := by omega
      have hIndex : a + (j - 1) + 1 = a + j := by omega
      apply clause_true_of_mem (lit := counter a (j - 1) false)
      · simp [counterStep, hj]
      · apply counter_neg
        rw [hIndex]
        omega

private theorem counterCarry_sat (assignment : Nat → Bool) (input : List (Literal Nat))
    (a j : Nat) (hi : a + j + 1 < input.length) :
    CNF.Clause.eval (sequentialWitness assignment input) (counterCarry a j) = true := by
  by_cases hOld : j + 1 ≤ prefixCount assignment input (a + j + 1)
  · have hNext := prefixCount_succ assignment input (a + j + 1) hi
    apply clause_true_of_mem (lit := counter (a + 1) j true)
    · simp [counterCarry]
    · apply counter_pos
      rw [show a + 1 + j + 1 = a + j + 1 + 1 by omega]
      omega
  · apply clause_true_of_mem (lit := counter a j false)
    · simp [counterCarry]
    · exact counter_neg hOld

private theorem counterOverflow_sat (assignment : Nat → Bool) (input : List (Literal Nat))
    (bound a : Nat) (hPositive : 0 < bound) (hi : a + bound < input.length)
    (hBound : input.countP (literalValue assignment) ≤ bound) :
    CNF.Clause.eval (sequentialWitness assignment input) (counterOverflow input bound a) =
      true := by
  cases hx : literalValue assignment (inputAt input (a + bound)) with
  | false =>
    apply clause_true_of_mem (lit := negInput (inputAt input (a + bound)))
    · simp [counterOverflow]
    · exact negInput_true hx
  | true =>
    have hNext := prefixCount_succ assignment input (a + bound) hi
    have hAll := prefixCount_le assignment input (a + bound + 1)
    simp [hx] at hNext
    apply clause_true_of_mem (lit := counter a (bound - 1) false)
    · simp [counterOverflow]
    · apply counter_neg
      rw [show a + (bound - 1) + 1 = a + bound by omega]
      omega

/-- Every assignment obeying the signed cardinality bound extends to an
assignment satisfying all counter clauses. This is the direction needed to
transfer a certificate of unsatisfiability back to the incidence conditions. -/
theorem sequentialAtMost_sat (assignment : Nat → Bool) (input : List (Literal Nat))
    (bound : Nat) (hBound : input.countP (literalValue assignment) ≤ bound) :
    (sequentialAtMost input bound).Sat (sequentialWitness assignment input) := by
  unfold sequentialAtMost CNF.Sat CNF.eval
  rw [Array.all_eq_true_iff_forall_mem]
  intro c hc
  by_cases hTrivial : input.length ≤ bound
  · simp [hTrivial] at hc
  by_cases hZero : bound = 0
  · subst bound
    simp only [hTrivial, if_false, if_true, List.mem_toArray] at hc
    obtain ⟨lit, hLit, rfl⟩ := List.mem_map.mp hc
    have hZeroCount : input.countP (literalValue assignment) = 0 := by omega
    have hFalse : literalValue assignment lit = false := by
      simpa using List.countP_eq_zero.mp hZeroCount lit hLit
    exact clause_true_of_mem (by simp) (negInput_true hFalse)
  by_cases hOne : bound + 1 = input.length
  · simp only [hTrivial, hZero, hOne, if_false, if_true, List.mem_toArray,
      List.mem_singleton] at hc
    subst c
    obtain ⟨lit, hLit, hFalse⟩ :=
      List.countP_lt_length_iff.mp (show input.countP (literalValue assignment) < input.length by
        omega)
    exact clause_true_of_mem (List.mem_map_of_mem hLit) (negInput_true hFalse)
  · simp only [hTrivial, hZero, hOne, if_false, List.mem_toArray] at hc
    obtain ⟨a, ha, hc⟩ := List.mem_flatMap.mp hc
    have haBound := List.mem_range.mp ha
    unfold counterColumn at hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨j, hj, hc⟩ := List.mem_flatMap.mp hc
      have hjBound := List.mem_range.mp hj
      rcases List.mem_cons.mp hc with rfl | hc
      · exact counterStep_sat assignment input a j (by omega)
      · by_cases haNext : a + 1 < input.length - bound
        · simp only [haNext, if_true, List.mem_singleton] at hc
          subst c
          exact counterCarry_sat assignment input a j (by omega)
        · simp [haNext] at hc
    · obtain rfl := List.mem_singleton.mp hc
      exact counterOverflow_sat assignment input bound a (by omega) (by omega) hBound

/-- The variable number used when the primary inputs have identifiers at most base. -/
def sequentialVarId (base bound : Nat) : SequentialVar → Nat
  | .inl v => v
  | .inr (a, j) => base + sequentialOffset bound a j

private def counterColumns (length bound : Nat) : Nat :=
  if bound + 1 < length then length - bound else 0

/-- Number of new identifiers allocated by the encoder. -/
def sequentialFresh (length bound : Nat) : Nat :=
  counterColumns length bound * bound

private def validCounterVar (primary : Nat → Prop) (bound columns : Nat) :
    SequentialVar → Prop
  | .inl v => primary v
  | .inr (a, j) => a < columns ∧ j < bound

private abbrev inCounterBlock (base bound columns : Nat) :=
  validCounterVar (fun v => v ≤ base) bound columns

private theorem sequentialVarId_injOn {base bound columns : Nat} {v w : SequentialVar}
    (hv : inCounterBlock base bound columns v) (hw : inCounterBlock base bound columns w)
    (h : sequentialVarId base bound v = sequentialVarId base bound w) : v = w := by
  cases v with
  | inl v =>
    cases w with
    | inl w => exact congrArg Sum.inl h
    | inr w =>
      obtain ⟨a, j⟩ := w
      change v = base + sequentialOffset bound a j at h
      change v ≤ base at hv
      have := sequentialOffset_pos bound a j
      omega
  | inr v =>
    obtain ⟨a, i⟩ := v
    cases w with
    | inl w =>
      change base + sequentialOffset bound a i = w at h
      change w ≤ base at hw
      have := sequentialOffset_pos bound a i
      omega
    | inr w =>
      obtain ⟨b, j⟩ := w
      change base + sequentialOffset bound a i = base + sequentialOffset bound b j at h
      obtain ⟨rfl, rfl⟩ :=
        sequentialOffset_injective hv.2 hw.2 (Nat.add_left_cancel h)
      rfl

private theorem sequentialAtMost_lit_in_block (input : List (Literal Nat)) (bound : Nat)
    {primary : Nat → Prop} (hInput : ∀ l ∈ input, primary l.1) {c : CNF.Clause SequentialVar}
    (hc : c ∈ (sequentialAtMost input bound).clauses) {l : Literal SequentialVar} (hl : l ∈ c) :
    validCounterVar primary bound (counterColumns input.length bound) l.1 := by
  have hNeg (x : Literal Nat) (hx : x ∈ input) :
      validCounterVar primary bound (counterColumns input.length bound) (negInput x).1 :=
    hInput x hx
  have hAt (i : Nat) (hi : i < input.length) :
      validCounterVar primary bound (counterColumns input.length bound) (negInput (inputAt input i)).1 := by
    exact hNeg _ (by simp [inputAt, hi])
  unfold sequentialAtMost at hc
  by_cases hTrivial : input.length ≤ bound
  · simp [hTrivial] at hc
  by_cases hZero : bound = 0
  · subst bound
    simp only [hTrivial, if_false, if_true, List.mem_toArray] at hc
    obtain ⟨lit, hLit, rfl⟩ := List.mem_map.mp hc
    obtain rfl := List.mem_singleton.mp hl
    exact hNeg lit hLit
  by_cases hOne : bound + 1 = input.length
  · simp only [hTrivial, hZero, hOne, if_false, if_true, List.mem_toArray,
      List.mem_singleton] at hc
    subst c
    obtain ⟨lit, hLit, rfl⟩ := List.mem_map.mp hl
    exact hNeg lit hLit
  · simp only [hTrivial, hZero, hOne, if_false, List.mem_toArray] at hc
    have hColumns : counterColumns input.length bound = input.length - bound :=
      if_pos (by omega)
    rw [hColumns] at hAt ⊢
    obtain ⟨a, ha, hc⟩ := List.mem_flatMap.mp hc
    have haBound := List.mem_range.mp ha
    unfold counterColumn at hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨j, hj, hc⟩ := List.mem_flatMap.mp hc
      have hjBound := List.mem_range.mp hj
      rcases List.mem_cons.mp hc with rfl | hc
      · by_cases hjZero : j = 0
        · simp [counterStep, hjZero] at hl
          rcases hl with rfl | rfl
          · exact hAt _ (by omega)
          · exact ⟨haBound, by omega⟩
        · simp [counterStep, hjZero] at hl
          rcases hl with rfl | rfl | rfl
          · exact hAt _ (by omega)
          · exact ⟨haBound, by omega⟩
          · exact ⟨haBound, hjBound⟩
      · by_cases haNext : a + 1 < input.length - bound
        · simp only [haNext, if_true, List.mem_singleton] at hc
          subst c
          simp [counterCarry] at hl
          rcases hl with rfl | rfl
          · exact ⟨haBound, hjBound⟩
          · exact ⟨haNext, hjBound⟩
        · simp [haNext] at hc
    · obtain rfl := List.mem_singleton.mp hc
      simp [counterOverflow] at hl
      rcases hl with rfl | rfl
      · exact hAt _ (by omega)
      · exact ⟨haBound, by omega⟩

private def numberedLiteral (base bound : Nat) (l : Literal SequentialVar) : Literal Nat :=
  (sequentialVarId base bound l.1, l.2)

/-- A sequential counter with the DIMACS numbering of its auxiliary variables. -/
def sequentialDimacsAtMost (input : List (Literal Nat)) (bound base : Nat) : CNF Nat :=
  ⟨(sequentialAtMost input bound).clauses.map (List.map (numberedLiteral base bound))⟩

/-- All numbered variables fit in the primary block followed by the allocated
counter block. -/
theorem sequentialDimacsAtMost_vars_le (input : List (Literal Nat)) (bound base : Nat)
    (hInput : ∀ l ∈ input, l.1 ≤ base) {c : CNF.Clause Nat}
    (hc : c ∈ (sequentialDimacsAtMost input bound base).clauses) {l : Literal Nat} (hl : l ∈ c) :
    l.1 ≤ base + sequentialFresh input.length bound := by
  change c ∈ (sequentialAtMost input bound).clauses.map (List.map (numberedLiteral base bound)) at hc
  obtain ⟨row, hRow, rfl⟩ := Array.mem_map.mp hc
  obtain ⟨lit, hLit, rfl⟩ := List.mem_map.mp hl
  have hBlock := sequentialAtMost_lit_in_block input bound (primary := (· ≤ base))
    hInput hRow hLit
  obtain ⟨v, sign⟩ := lit
  cases v with
  | inl v =>
    change v ≤ base at hBlock
    change v ≤ base + sequentialFresh input.length bound
    omega
  | inr v =>
    obtain ⟨a, j⟩ := v
    have hTwo : 2 ≤ counterColumns input.length bound := by
      by_cases h : bound + 1 < input.length
      · rw [counterColumns, if_pos h]
        omega
      · have ha := hBlock.1
        rw [counterColumns, if_neg h] at ha
        omega
    exact Nat.add_le_add_left (sequentialOffset_le_block hTwo hBlock.1 hBlock.2) base

/-- If the input numbers are positive, all numbered clauses use positive
DIMACS IDs. -/
theorem sequentialDimacsAtMost_vars_pos (input : List (Literal Nat)) (bound base : Nat)
    (hInput : ∀ l ∈ input, 0 < l.1) {c : CNF.Clause Nat}
    (hc : c ∈ (sequentialDimacsAtMost input bound base).clauses) {l : Literal Nat} (hl : l ∈ c) :
    0 < l.1 := by
  change c ∈ (sequentialAtMost input bound).clauses.map (List.map (numberedLiteral base bound)) at hc
  obtain ⟨row, hRow, rfl⟩ := Array.mem_map.mp hc
  obtain ⟨lit, hLit, rfl⟩ := List.mem_map.mp hl
  have hBlock := sequentialAtMost_lit_in_block input bound hInput hRow hLit
  obtain ⟨v, sign⟩ := lit
  cases v with
  | inl v => exact hBlock
  | inr v =>
    obtain ⟨a, j⟩ := v
    change 0 < base + sequentialOffset bound a j
    have hOffset := sequentialOffset_pos bound a j
    omega

private noncomputable def numberedWitness (base bound columns : Nat)
    (assignment : SequentialVar → Bool) (n : Nat) : Bool := by
  classical
  exact if h : ∃ v, inCounterBlock base bound columns v ∧ sequentialVarId base bound v = n then
    assignment (Classical.choose h) else false

private theorem numberedWitness_agrees {base bound columns : Nat}
    {assignment : SequentialVar → Bool} {v : SequentialVar}
    (hv : inCounterBlock base bound columns v) :
    numberedWitness base bound columns assignment (sequentialVarId base bound v) =
      assignment v := by
  classical
  have h : ∃ w, inCounterBlock base bound columns w ∧
      sequentialVarId base bound w = sequentialVarId base bound v := ⟨v, hv, rfl⟩
  unfold numberedWitness
  rw [dif_pos h]
  obtain ⟨hChosen, hId⟩ := Classical.choose_spec h
  rw [sequentialVarId_injOn hChosen hv hId]

/-- A signed-cardinality solution extends to a solution of the numbered clauses
while preserving every primary variable through base. -/
theorem sequentialDimacsAtMost_sat (assignment : Nat → Bool) (input : List (Literal Nat))
    (bound base : Nat) (hInput : ∀ l ∈ input, l.1 ≤ base)
    (hBound : input.countP (literalValue assignment) ≤ bound) :
    ∃ extended : Nat → Bool,
      (∀ v ≤ base, extended v = assignment v) ∧
        (sequentialDimacsAtMost input bound base).Sat extended := by
  let witness := sequentialWitness assignment input
  let extended := numberedWitness base bound (counterColumns input.length bound) witness
  refine ⟨extended, ?_, ?_⟩
  · intro v hv
    exact numberedWitness_agrees (v := .inl v) hv
  · have hSat := sequentialAtMost_sat assignment input bound hBound
    unfold CNF.Sat CNF.eval at hSat ⊢
    rw [Array.all_eq_true_iff_forall_mem] at hSat ⊢
    intro c hc
    change c ∈ (sequentialAtMost input bound).clauses.map
      (List.map (numberedLiteral base bound)) at hc
    obtain ⟨row, hRow, rfl⟩ := Array.mem_map.mp hc
    have hTrue := hSat row hRow
    simp only [CNF.Clause.eval, List.any_eq_true] at hTrue
    obtain ⟨l, hLit, hValue⟩ := hTrue
    apply clause_true_of_mem (lit := numberedLiteral base bound l) (List.mem_map_of_mem hLit)
    have hValid := sequentialAtMost_lit_in_block input bound (primary := (· ≤ base))
      hInput hRow hLit
    have hAgreement := numberedWitness_agrees (assignment := witness) hValid
    change (extended (sequentialVarId base bound l.1) == l.2) = true
    change extended (sequentialVarId base bound l.1) = witness l.1 at hAgreement
    rw [hAgreement]
    exact hValue

end Erdos151.Order67
