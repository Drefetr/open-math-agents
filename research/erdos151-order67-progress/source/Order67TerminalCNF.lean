import Std.Tactic.BVDecide.LRAT

/-! The Boolean encoding of terminal compatibility and compulsory low-mask coverage. -/

namespace Erdos151.Order67

open Std.Sat
open Std.Tactic.BVDecide.LRAT

/-- Each row group and mask group needs an active member. A forbidden pair
records either two incompatible terminals or a terminal with an unavailable mask. -/
structure TerminalCoverageInstance where
  rowGroups : Array (List Nat)
  maskGroups : Array (List Nat)
  forbidden : Array (Nat × Nat)

def TerminalCoverageInstance.formula (P : TerminalCoverageInstance) : CNF Nat :=
  let positive (group : List Nat) := group.map fun v => (v, true)
  ⟨P.rowGroups.map positive ++ P.maskGroups.map positive ++
    P.forbidden.map (fun (u, v) => [(u, false), (v, false)])⟩

def TerminalCoverageInstance.covered (P : TerminalCoverageInstance) (active : Nat → Bool) : Prop :=
  (∀ group ∈ P.rowGroups, ∃ v ∈ group, active v = true) ∧
  (∀ group ∈ P.maskGroups, ∃ v ∈ group, active v = true) ∧
  (∀ pair ∈ P.forbidden, active pair.1 = false ∨ active pair.2 = false)

theorem terminal_formula_sat_iff (P : TerminalCoverageInstance) (active : Nat → Bool) :
    P.formula.Sat active ↔ P.covered active := by
  simp [-Array.all_eq_true, TerminalCoverageInstance.formula, TerminalCoverageInstance.covered,
    CNF.Sat, CNF.eval, CNF.Clause.eval, Array.all_eq_true_iff_forall_mem,
    List.any_map, List.any_eq_true, Bool.and_assoc]

/-- The LRAT checker can rule out every compatible family of rows and masks
once those conditions have been expressed as the instance. -/
theorem no_terminal_coverage_of_lrat (P : TerminalCoverageInstance) (trace : Array IntAction)
    (hCheck : check trace P.formula) : ¬ ∃ active, P.covered active := by
  rintro ⟨active, hCovered⟩
  have hTrue := (terminal_formula_sat_iff P active).mpr hCovered
  have hFalse := check_sound trace P.formula hCheck active
  simp [CNF.Sat, hFalse] at hTrue

/-- An active member witnesses the positive clause for its group. -/
theorem terminal_positive_clause {a : Nat → Bool} {group : List Nat}
    (h : ∃ v ∈ group, a v = true) : CNF.Clause.eval a (group.map fun v => (v, true)) = true := by
  simpa [CNF.Clause.eval, List.any_map, List.any_eq_true] using h

/-- A forbidden pair contributes a true clause when either member is inactive. -/
theorem terminal_forbidden_clause {a : Nat → Bool} {u v : Nat}
    (h : a u = false ∨ a v = false) : CNF.Clause.eval a [(u, false), (v, false)] = true := by
  simpa [CNF.Clause.eval] using h

/-- Resolve two clauses at complementary literals of the given variable. -/
theorem terminal_resolve {a : Nat → Bool} {left right : CNF.Clause Nat} (pivot : Nat)
    (hLeft : left.eval a = true) (hRight : right.eval a = true)
    (hLeftPivot : !left.contains (pivot, false))
    (hRightPivot : !right.contains (pivot, true)) :
    CNF.Clause.eval a
      ((left.filter fun v => v.1 != pivot) ++ (right.filter fun v => v.1 != pivot)) = true := by
  simp only [CNF.Clause.eval, List.any_eq_true] at hLeft hRight ⊢
  by_cases h : a pivot = true
  · obtain ⟨⟨v, value⟩, hMem, hValue⟩ := hRight
    simp only [beq_iff_eq] at hValue
    have hDifferent : v ≠ pivot := by
      rintro rfl
      have hTrue : value = true := hValue.symm.trans h
      exact (show (v, true) ∉ right by simpa using hRightPivot) (by simpa only [hTrue] using hMem)
    exact ⟨(v, value), List.mem_append_right _ (List.mem_filter.mpr ⟨hMem, by simp [hDifferent]⟩),
      by simpa using hValue⟩
  · obtain ⟨⟨v, value⟩, hMem, hValue⟩ := hLeft
    simp only [beq_iff_eq] at hValue
    have hDifferent : v ≠ pivot := by
      rintro rfl
      have hFalse : value = false := by simpa [← hValue] using h
      exact (show (v, false) ∉ left by simpa using hLeftPivot) (by simpa only [hFalse] using hMem)
    exact ⟨(v, value), List.mem_append_left _ (List.mem_filter.mpr ⟨hMem, by simp [hDifferent]⟩),
      by simpa using hValue⟩

end Erdos151.Order67
