import Order67SequentialBatch
import Mathlib.Data.Nat.Bitwise

/-! Interpreted Boolean gates and their numbered coverage formula. -/

namespace Erdos151.Order67

open Std.Sat

/-- Negate a signed literal without changing its variable number. -/
def coverageNeg (lit : Literal Nat) : Literal Nat := (lit.1, !lit.2)

@[simp] theorem coverageNeg_var (lit : Literal Nat) : (coverageNeg lit).1 = lit.1 := rfl

@[simp] theorem literalValue_coverageNeg (a : Nat → Bool) (lit : Literal Nat) :
    literalValue a (coverageNeg lit) = !literalValue a lit := by
  obtain ⟨v, sign⟩ := lit
  cases sign <;> cases h : a v <;> simp [coverageNeg, literalValue, h]

/-- Counts are positional, including repeated variables and mixed signs. -/
theorem coverage_count_add_neg (a : Nat → Bool) (input : List (Literal Nat)) :
    input.countP (literalValue a) + (input.map coverageNeg).countP (literalValue a) = input.length := by
  simpa [Function.comp_def] using
    (List.length_eq_countP_add_countP (literalValue a) (l := input)).symm

/-- Establish a plain clause by exhibiting one satisfied literal. -/
theorem coverage_clause_sat_of_true {a : Nat → Bool} {clause : CNF.Clause Nat}
    {lit : Literal Nat} (hMem : lit ∈ clause) (hTrue : literalValue a lit = true) :
    clause.eval a = true := by
  change clause.any (literalValue a) = true
  exact List.any_eq_true.mpr ⟨lit, hMem, hTrue⟩

/-- The clause excluding an exact signed pattern holds if a single input
bit disagrees with that pattern. -/
theorem coverage_pattern_blocker_sat {a : Nat → Bool} {pattern : List (Literal Nat)}
    (h : ∃ lit ∈ pattern, literalValue a lit = false) :
    CNF.Clause.eval a (pattern.map coverageNeg) = true := by
  obtain ⟨lit, hMem, hFalse⟩ := h
  exact coverage_clause_sat_of_true (lit := coverageNeg lit)
    (List.mem_map.mpr ⟨lit, hMem, rfl⟩) (by simp [hFalse])

/-- At each bit of numerically sorted masks, an equal more-significant
prefix excludes the pair `true, false`. -/
theorem coverage_lex_step_sat {a : Nat → Bool} {sameAbove left right : Literal Nat} {x y k : Nat}
    (hSorted : x ≤ y) (hLeft : literalValue a left = x.testBit k)
    (hRight : literalValue a right = y.testBit k)
    (hPrefix : literalValue a sameAbove = true → ∀ j, k < j → x.testBit j = y.testBit j) :
    CNF.Clause.eval a [coverageNeg sameAbove, coverageNeg left, right] = true := by
  cases hp : literalValue a sameAbove with
  | false => exact coverage_clause_sat_of_true (lit := coverageNeg sameAbove) (by simp) (by simp [hp])
  | true =>
    cases hl : literalValue a left with
    | false => exact coverage_clause_sat_of_true (lit := coverageNeg left) (by simp) (by simp [hl])
    | true =>
      cases hr : literalValue a right with
      | true => exact coverage_clause_sat_of_true (lit := right) (by simp) hr
      | false =>
        have hBad := Nat.lt_of_testBit k (hRight.symm.trans hr) (hLeft.symm.trans hl)
          (fun j hj => (hPrefix hp j hj).symm)
        exact False.elim (Nat.not_lt_of_ge hSorted hBad)

/-- Gate outputs and inputs refer to signed primary literals. The auxiliary
cells of a threshold counter are allocated only when compiling the batch. -/
inductive RootCoverageGate where
  | constant (out : Literal Nat) (value : Bool)
  | conjunction (out : Literal Nat) (input : List (Literal Nat))
  | agreement (out left right : Literal Nat)
  | threshold (out : Literal Nat) (input : List (Literal Nat)) (minimum : Nat)

namespace RootCoverageGate

def output : RootCoverageGate → Literal Nat
  | .constant out _ | .conjunction out _ | .agreement out _ _ | .threshold out _ _ => out

def inputs : RootCoverageGate → List (Literal Nat)
  | .constant _ _ => []
  | .conjunction _ input | .threshold _ input _ => input
  | .agreement _ left right => [left, right]

/-- The Boolean function of a gate, evaluated on a primary assignment. -/
def value (a : Nat → Bool) : RootCoverageGate → Bool
  | .constant _ b => b
  | .conjunction _ input => input.all (literalValue a)
  | .agreement _ left right => literalValue a left == literalValue a right
  | .threshold _ input minimum => decide (minimum ≤ input.countP (literalValue a))

def interpreted (a : Nat → Bool) (gate : RootCoverageGate) : Prop :=
  literalValue a gate.output = gate.value a

def primary (gate : RootCoverageGate) (base : Nat) : Prop :=
  gate.output.1 ≤ base ∧ ∀ lit ∈ gate.inputs, lit.1 ≤ base

/-- Constants, conjunctions, and agreements use plain clauses. Thresholds
with constant values also use a single unit clause. -/
def plainClauses : RootCoverageGate → List (CNF.Clause Nat)
  | .constant out b => [[if b then out else coverageNeg out]]
  | .conjunction out input =>
    (out :: input.map coverageNeg) :: input.map (fun i => [coverageNeg out, i])
  | .agreement out left right =>
    [[coverageNeg out, coverageNeg left, right], [coverageNeg out, left, coverageNeg right],
     [out, coverageNeg left, coverageNeg right], [out, left, right]]
  | .threshold out input minimum =>
    if minimum = 0 then [[out]] else if input.length < minimum then [[coverageNeg out]] else []

/-- A nonconstant threshold has one upper bound for each value of its
output. For true output, count the false inputs. -/
def requests : RootCoverageGate → List SequentialRequest
  | .threshold out input minimum =>
    if minimum = 0 ∨ input.length < minimum then [] else
      [⟨input.map coverageNeg, input.length - minimum, some out⟩,
       ⟨input, minimum - 1, some (coverageNeg out)⟩]
  | _ => []

theorem plainClauses_sat (gate : RootCoverageGate) (a : Nat → Bool)
    (h : gate.interpreted a) {clause : CNF.Clause Nat} (hc : clause ∈ gate.plainClauses) :
    clause.eval a = true := by
  cases gate with
  | constant out b =>
    have hOut : literalValue a out = b := h
    cases b with
    | false =>
      simp [plainClauses] at hc
      subst clause
      exact coverage_clause_sat_of_true (lit := coverageNeg out) (by simp) (by simp [hOut])
    | true =>
      simp [plainClauses] at hc
      subst clause
      exact coverage_clause_sat_of_true (lit := out) (by simp) hOut
  | conjunction out input =>
    have hOut : literalValue a out = input.all (literalValue a) := h
    rcases List.mem_cons.mp hc with rfl | hc
    · cases hAll : input.all (literalValue a) with
      | true => exact coverage_clause_sat_of_true (List.mem_cons_self) (hOut.trans hAll)
      | false =>
        obtain ⟨i, hi, hFalse⟩ := List.all_eq_false.mp hAll
        exact coverage_clause_sat_of_true (lit := coverageNeg i)
          (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, hi, rfl⟩)) (by simpa using hFalse)
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
      cases hAll : input.all (literalValue a) with
      | true => exact coverage_clause_sat_of_true (by simp) (List.all_eq_true.mp hAll i hi)
      | false =>
        exact coverage_clause_sat_of_true (lit := coverageNeg out) (by simp) (by simp [hOut, hAll])
  | agreement out left right =>
    have hOut : literalValue a out = (literalValue a left == literalValue a right) := h
    simp only [plainClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;>
      change (List.any _ (literalValue a)) = true <;>
      cases hL : literalValue a left <;> cases hR : literalValue a right <;>
      simp [hOut, hL, hR]
  | threshold out input minimum =>
    have hOut : literalValue a out = decide (minimum ≤ input.countP (literalValue a)) := h
    by_cases hZero : minimum = 0
    · simp [plainClauses, hZero] at hc
      subst clause
      exact coverage_clause_sat_of_true (lit := out) (by simp) (by simp [hOut, hZero])
    · by_cases hLarge : input.length < minimum
      · simp [plainClauses, hZero, hLarge] at hc
        subst clause
        have hSmall : ¬ minimum ≤ input.countP (literalValue a) :=
          Nat.not_le.mpr (lt_of_le_of_lt List.countP_le_length hLarge)
        exact coverage_clause_sat_of_true (lit := coverageNeg out) (by simp) (by simp [hOut, hSmall])
      · simp [plainClauses, hZero, hLarge] at hc

theorem requests_valid (gate : RootCoverageGate) (a : Nat → Bool)
    (h : gate.interpreted a) {r : SequentialRequest} (hr : r ∈ gate.requests) :
    r.valid a := by
  cases gate <;> try solve | simp [requests] at hr
  rename_i out input minimum
  have hOut : literalValue a out = decide (minimum ≤ input.countP (literalValue a)) := h
  by_cases hTrivial : minimum = 0 ∨ input.length < minimum
  · simp [requests, hTrivial] at hr
  · simp only [requests, hTrivial, if_false, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · constructor
      · intro guard hGuard hTrue
        cases Option.some.inj hGuard
        have hCount : minimum ≤ input.countP (literalValue a) := of_decide_eq_true (hOut.symm.trans hTrue)
        have hComplement := coverage_count_add_neg a input
        change (input.map coverageNeg).countP (literalValue a) ≤ input.length - minimum
        omega
      · simp
    · constructor
      · intro guard hGuard hTrue
        cases Option.some.inj hGuard
        have hCount : ¬ minimum ≤ input.countP (literalValue a) := by simpa [hOut] using hTrue
        change input.countP (literalValue a) ≤ minimum - 1
        omega
      · simp

theorem plainClauses_primary (gate : RootCoverageGate) {base : Nat} (h : gate.primary base)
    {clause : CNF.Clause Nat} (hc : clause ∈ gate.plainClauses) {lit : Literal Nat} (hl : lit ∈ clause) :
    lit.1 ≤ base := by
  cases gate with
  | constant out b =>
    cases b <;> simp [plainClauses] at hc <;> subst clause <;>
      simpa [primary, output, List.mem_singleton.mp hl] using h.1
  | conjunction out input =>
    rcases List.mem_cons.mp hc with rfl | hc
    · rcases List.mem_cons.mp hl with rfl | hl
      · exact h.1
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
        exact h.2 i hi
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
      rcases List.mem_cons.mp hl with rfl | hl
      · exact h.1
      · rw [List.mem_singleton.mp hl]
        exact h.2 i hi
  | agreement out left right =>
    have hL : left.1 ≤ base := h.2 _ (by simp [inputs])
    have hR : right.1 ≤ base := h.2 _ (by simp [inputs])
    have hOut : out.1 ≤ base := h.1
    simp only [plainClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
      rcases hl with rfl | rfl | rfl <;> first | exact hL | exact hR | exact hOut
  | threshold out input minimum =>
    by_cases hZero : minimum = 0
    · simp [plainClauses, hZero] at hc
      subst clause
      cases List.mem_singleton.mp hl
      exact h.1
    · by_cases hLarge : input.length < minimum
      · simp [plainClauses, hZero, hLarge] at hc
        subst clause
        cases List.mem_singleton.mp hl
        exact h.1
      · simp [plainClauses, hZero, hLarge] at hc

theorem requests_primary (gate : RootCoverageGate) {base : Nat} (h : gate.primary base)
    {r : SequentialRequest} (hr : r ∈ gate.requests) : r.primary base := by
  cases gate <;> try solve | simp [requests] at hr
  rename_i out input minimum
  by_cases hTrivial : minimum = 0 ∨ input.length < minimum
  · simp [requests, hTrivial] at hr
  · simp only [requests, hTrivial, if_false, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · constructor
      · intro lit hl
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
        exact h.2 i hi
      · intro guard hg
        cases Option.some.inj hg
        exact h.1
    · constructor
      · exact h.2
      · intro guard hg
        cases Option.some.inj hg
        exact h.1

end RootCoverageGate

/-- The two signed requests expressing a chosen rank's exact width. -/
def coverageExactCount (input : List (Literal Nat)) (count : Nat) (guard : Literal Nat) :
    List SequentialRequest :=
  [⟨input, count, some guard⟩, ⟨input.map coverageNeg, input.length - count, some guard⟩]

theorem coverageExactCount_valid {input : List (Literal Nat)} {count : Nat} {guard : Literal Nat}
    {a : Nat → Bool} (hCount : literalValue a guard = true → input.countP (literalValue a) = count)
    {r : SequentialRequest} (hr : r ∈ coverageExactCount input count guard) : r.valid a := by
  simp only [coverageExactCount, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · constructor
    · intro g hg ht
      cases Option.some.inj hg
      exact Nat.le_of_eq (hCount ht)
    · simp
  · constructor
    · intro g hg ht
      cases Option.some.inj hg
      have hc := hCount ht
      have he := coverage_count_add_neg a input
      change (input.map coverageNeg).countP (literalValue a) ≤ input.length - count
      omega
    · simp

/-- Each threshold test for a missing one or two contributes one to the
total high-crossing shortage. -/
theorem coverage_shortage_count (q : Nat) :
    [decide (q < 1), decide (q < 2)].countP id = 2 - q := by
  by_cases hOne : q < 1 <;> by_cases hTwo : q < 2 <;> simp [hOne, hTwo] <;> omega

/-- Plain constraints stay first, followed by gate clauses. All numbered
sequential auxiliaries are allocated above the primary base. -/
def rootCoverageFormula (gates : List RootCoverageGate) (plain : List (CNF.Clause Nat))
    (requests : List SequentialRequest) (base : Nat) : CNF Nat :=
  plainAndSequential ⟨(plain ++ gates.flatMap RootCoverageGate.plainClauses).toArray⟩
    (requests ++ gates.flatMap RootCoverageGate.requests) base

/-- An interpreted assignment satisfying the explicit plain constraints and
cardinality requests extends to a model of the numbered formula. -/
theorem rootCoverageFormula_sat (gates : List RootCoverageGate) (plain : List (CNF.Clause Nat))
    (requests : List SequentialRequest) (base : Nat) (a : Nat → Bool)
    (hGates : ∀ g ∈ gates, g.interpreted a)
    (hGatePrimary : ∀ g ∈ gates, g.primary base)
    (hPlain : ∀ c ∈ plain, c.eval a = true)
    (hPlainPrimary : ∀ c ∈ plain, ∀ l ∈ c, l.1 ≤ base)
    (hRequest : ∀ r ∈ requests, r.valid a)
    (hRequestPrimary : ∀ r ∈ requests, r.primary base) :
    ∃ extended : Nat → Bool, (∀ v ≤ base, extended v = a v) ∧
      (rootCoverageFormula gates plain requests base).Sat extended := by
  apply plainAndSequential_sat _ _ base base a le_rfl
  · unfold CNF.Sat CNF.eval
    apply Array.all_eq_true_iff_forall_mem.mpr
    intro c hc
    simp only [List.mem_toArray, List.mem_append, List.mem_flatMap] at hc
    rcases hc with hc | ⟨g, hg, hc⟩
    · exact hPlain c hc
    · exact g.plainClauses_sat a (hGates g hg) hc
  · intro c hc l hl
    simp only [List.mem_toArray, List.mem_append, List.mem_flatMap] at hc
    rcases hc with hc | ⟨g, hg, hc⟩
    · exact hPlainPrimary c hc l hl
    · exact g.plainClauses_primary (hGatePrimary g hg) hc hl
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact hRequestPrimary r hr
    · obtain ⟨g, hg, hr⟩ := List.mem_flatMap.mp hr
      exact g.requests_primary (hGatePrimary g hg) hr
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact hRequest r hr
    · obtain ⟨g, hg, hr⟩ := List.mem_flatMap.mp hr
      exact g.requests_valid a (hGates g hg) hr

end Erdos151.Order67
