import Order67ArchivedFiveFormula
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Lean.Elab.Tactic.Omega

/-! Actual low-mask model for the 360b archived formula. -/

namespace Erdos151.Order67.ArchivedFiveMaskModel

open Finset Std.Sat

def maskCode : Nat -> Nat
  | 6 => 3072
  | 9 => 1536
  | 11 => 9984
  | 15 => 11328
  | 17 => 11296
  | 19 => 9760
  | 20 => 1824
  | 21 => 10016
  | 23 => 10912
  | 24 => 3168
  | 25 => 11360
  | 28 => 1040
  | 34 => 1136
  | 35 => 2288
  | 38 => 1032
  | 40 => 1352
  | 41 => 1320
  | 44 => 1128
  | 45 => 1384
  | 50 => 4216
  | 53 => 1028
  | 56 => 1316
  | 60 => 932
  | 65 => 4276
  | 70 => 4396
  | 73 => 1026
  | 76 => 1346
  | 82 => 4306
  | 87 => 4426
  | 92 => 4486
  | 95 => 1025
  | 98 => 1345
  | 104 => 4305
  | 109 => 4425
  | 114 => 4485
  | 119 => 4483
  | 122 => 4419
  | 124 => 4291
  | 125 => 451
  | _ => 0

def usedIds : List Nat :=
  [6, 9, 11, 15, 17, 19, 20, 21, 23, 24, 25, 28, 34, 35, 38, 40, 41, 44, 45,
    50, 53, 56, 60, 65, 70, 73, 76, 82, 87, 92, 95, 98, 104, 109, 114, 119, 122, 124, 125]

def hitIds : List Nat :=
  [11, 15, 17, 19, 20, 21, 24, 25, 34, 40, 41, 44, 45, 56, 76, 98]

def heavyIds : List Nat :=
  [21, 23, 25, 35, 45, 50, 60, 65, 70, 82, 87, 92, 104, 109, 114, 119, 122,
    124, 125, 6, 9, 28, 38, 53, 73, 95]

/-- The high-label set encoded by one archived primary ID. -/
def decodedMask (id : Nat) : Finset (Fin 14) :=
  univ.filter fun i => (maskCode id).testBit i.val

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The 39 displayed IDs denote pairwise distinct decoded masks. -/
theorem decodedMask_codebook_pairwise :
    usedIds.Pairwise (fun i j => decodedMask i ≠ decodedMask j) := by
  decide +kernel

open Classical in
/-- A mask ID is present when some actual low realizes exactly its decoded
high-contact set. The finite used-ID restriction keeps unrelated variables
and the three guards separate. -/
noncomputable def presentIds {n : Nat} (L : Finset (Fin n))
    (mask : Fin n → Finset (Fin 14)) : Finset Nat :=
  usedIds.toFinset.filter fun id => ∃ l ∈ L, mask l = decodedMask id

/-- Guard 214 selects the requested alternative; the duplicate alternatives
215 and 216 are false. All other primary IDs indicate mask presence. -/
noncomputable def assignment (present : Finset Nat) (id : Nat) : Bool := by
  classical
  exact if id = 214 then true else if id = 215 ∨ id = 216 then false else decide (id ∈ present)

open Classical in
theorem presentIds_mem {n : Nat} (L : Finset (Fin n)) (mask : Fin n → Finset (Fin 14))
    {id : Nat} (hUsed : id ∈ usedIds) :
    id ∈ presentIds L mask ↔ ∃ l ∈ L, mask l = decodedMask id := by
  simp [presentIds, hUsed]

open Classical in
private theorem count_positive_literals (ids : List Nat) (P : Finset Nat)
    (hNodup : ids.Nodup) (hSmall : ∀ i ∈ ids, i < 214) :
    ((ids.map fun i => (i, true)).countP (literalValue (assignment P))) =
      (ids.toFinset.filter fun i => i ∈ P).card := by
  rw [List.countP_map, List.countP_eq_length_filter]
  rw [← List.toFinset_card_of_nodup (hNodup.filter _), List.toFinset_filter]
  congr 1
  apply Finset.filter_congr
  intro i hi
  have hiSmall := hSmall i (List.mem_toFinset.mp hi)
  have hi214 : i ≠ 214 := by omega
  have hi215 : i ≠ 215 := by omega
  have hi216 : i ≠ 216 := by omega
  simp [literalValue, assignment, hi214, hi215, hi216]

open Classical in
/-- The four shared-mask pools and the two physical cardinal bounds make
the numeric primary assignment satisfy the reduced blueprint. -/
theorem assignment_satisfies_blueprint (P : Finset Nat)
    (hPool0 : 95 ∈ P ∨ 98 ∈ P) (hPool1 : 73 ∈ P ∨ 76 ∈ P)
    (hPool2 : 53 ∈ P ∨ 56 ∈ P) (hPool4 : 28 ∈ P ∨ 34 ∈ P)
    (hHit : (hitIds.toFinset.filter fun i => i ∈ P).card ≤ 2)
    (hHeavy : (heavyIds.toFinset.filter fun i => i ∈ P).card ≤ 1) :
    ArchivedFiveFormula.plain.Sat (assignment P) ∧
      ∀ r ∈ ArchivedFiveFormula.requests, r.valid (assignment P) := by
  have hHitCount : ((hitIds.map fun i => (i, true)).countP
      (literalValue (assignment P))) ≤ 2 := by
    rw [count_positive_literals hitIds P (by decide) (by
      intro i hi
      simp [hitIds] at hi
      omega)]
    exact hHit
  have hHeavyCount : ((heavyIds.map fun i => (i, true)).countP
      (literalValue (assignment P))) ≤ 1 := by
    rw [count_positive_literals heavyIds P (by decide) (by
      intro i hi
      simp [heavyIds] at hi
      omega)]
    exact hHeavy
  constructor
  · rcases hPool0 with h0 | h0 <;> rcases hPool1 with h1 | h1 <;>
      rcases hPool2 with h2 | h2 <;> rcases hPool4 with h4 | h4 <;>
      simp [CNF.Sat, CNF.eval, ArchivedFiveFormula.plain, CNF.Clause.eval,
        assignment, h0, h1, h2, h4]
  · intro r hr
    simp only [ArchivedFiveFormula.requests, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [SequentialRequest.valid, literalValue, assignment, hitIds] using hHitCount
    · simpa [SequentialRequest.valid, literalValue, assignment, heavyIds] using hHeavyCount
    · simp [SequentialRequest.valid, literalValue, assignment]
    · simp [SequentialRequest.valid, literalValue, assignment]
    · simp [SequentialRequest.valid, literalValue, assignment]
    · simp [SequentialRequest.valid, literalValue, assignment]

open Classical in
/-- A satisfying primary assignment extends to the complete numbered
sequential formula. -/
theorem assignment_extends_to_formula (P : Finset Nat)
    (hPool0 : 95 ∈ P ∨ 98 ∈ P) (hPool1 : 73 ∈ P ∨ 76 ∈ P)
    (hPool2 : 53 ∈ P ∨ 56 ∈ P) (hPool4 : 28 ∈ P ∨ 34 ∈ P)
    (hHit : (hitIds.toFinset.filter fun i => i ∈ P).card ≤ 2)
    (hHeavy : (heavyIds.toFinset.filter fun i => i ∈ P).card ≤ 1) :
    ∃ extended, ArchivedFiveFormula.formula.Sat extended := by
  obtain ⟨hPlain, hValid⟩ := assignment_satisfies_blueprint P hPool0 hPool1 hPool2 hPool4 hHit hHeavy
  have hVars : ∀ c ∈ ArchivedFiveFormula.plain.clauses, ∀ l ∈ c,
      l.1 ≤ ArchivedFiveFormula.primaryBase := by
    simp [ArchivedFiveFormula.plain, ArchivedFiveFormula.primaryBase]
  have hPrimary : ∀ r ∈ ArchivedFiveFormula.requests, r.primary ArchivedFiveFormula.primaryBase := by
    simp [ArchivedFiveFormula.requests, SequentialRequest.primary, ArchivedFiveFormula.primaryBase]
  obtain ⟨extended, _, hSat⟩ := plainAndSequential_sat ArchivedFiveFormula.plain
    ArchivedFiveFormula.requests ArchivedFiveFormula.primaryBase ArchivedFiveFormula.primaryBase
    (assignment P) le_rfl hPlain hVars hPrimary hValid
  exact ⟨extended, hSat⟩

open Classical in
/-- The four required shared-mask pools and two physical cardinal bounds
construct a satisfying assignment to the exact archived formula. -/
theorem actual_mask_formula_sat {n : Nat} (L : Finset (Fin n))
    (mask : Fin n → Finset (Fin 14))
    (hPool0 : ∃ l ∈ L, mask l = decodedMask 95 ∨ mask l = decodedMask 98)
    (hPool1 : ∃ l ∈ L, mask l = decodedMask 73 ∨ mask l = decodedMask 76)
    (hPool2 : ∃ l ∈ L, mask l = decodedMask 53 ∨ mask l = decodedMask 56)
    (hPool4 : ∃ l ∈ L, mask l = decodedMask 28 ∨ mask l = decodedMask 34)
    (hHit : (hitIds.toFinset.filter fun i => i ∈ presentIds L mask).card ≤ 2)
    (hHeavy : (heavyIds.toFinset.filter fun i => i ∈ presentIds L mask).card ≤ 1) :
    ∃ extended, ArchivedFiveFormula.formula.Sat extended := by
  let P := presentIds L mask
  have hp0 : 95 ∈ P ∨ 98 ∈ P := by
    obtain ⟨l, hl, h | h⟩ := hPool0
    · exact Or.inl ((presentIds_mem L mask (by decide)).mpr ⟨l, hl, h⟩)
    · exact Or.inr ((presentIds_mem L mask (by decide)).mpr ⟨l, hl, h⟩)
  have hp1 : 73 ∈ P ∨ 76 ∈ P := by
    obtain ⟨l, hl, h | h⟩ := hPool1
    · exact Or.inl ((presentIds_mem L mask (by decide)).mpr ⟨l, hl, h⟩)
    · exact Or.inr ((presentIds_mem L mask (by decide)).mpr ⟨l, hl, h⟩)
  have hp2 : 53 ∈ P ∨ 56 ∈ P := by
    obtain ⟨l, hl, h | h⟩ := hPool2
    · exact Or.inl ((presentIds_mem L mask (by decide)).mpr ⟨l, hl, h⟩)
    · exact Or.inr ((presentIds_mem L mask (by decide)).mpr ⟨l, hl, h⟩)
  have hp4 : 28 ∈ P ∨ 34 ∈ P := by
    obtain ⟨l, hl, h | h⟩ := hPool4
    · exact Or.inl ((presentIds_mem L mask (by decide)).mpr ⟨l, hl, h⟩)
    · exact Or.inr ((presentIds_mem L mask (by decide)).mpr ⟨l, hl, h⟩)
  exact assignment_extends_to_formula P hp0 hp1 hp2 hp4 hHit hHeavy

open Classical in
/-- The physical conditions contradict the kernel-refuted archive. -/
theorem actual_mask_conditions_impossible {n : Nat} (L : Finset (Fin n))
    (mask : Fin n → Finset (Fin 14))
    (hPool0 : ∃ l ∈ L, mask l = decodedMask 95 ∨ mask l = decodedMask 98)
    (hPool1 : ∃ l ∈ L, mask l = decodedMask 73 ∨ mask l = decodedMask 76)
    (hPool2 : ∃ l ∈ L, mask l = decodedMask 53 ∨ mask l = decodedMask 56)
    (hPool4 : ∃ l ∈ L, mask l = decodedMask 28 ∨ mask l = decodedMask 34)
    (hHit : (hitIds.toFinset.filter fun i => i ∈ presentIds L mask).card ≤ 2)
    (hHeavy : (heavyIds.toFinset.filter fun i => i ∈ presentIds L mask).card ≤ 1) : False := by
  obtain ⟨extended, hSat⟩ := actual_mask_formula_sat L mask hPool0 hPool1 hPool2 hPool4 hHit hHeavy
  have hUnsat := ArchivedFiveFormula.formula_unsat extended
  simp [CNF.Sat, hUnsat] at hSat

end Erdos151.Order67.ArchivedFiveMaskModel
