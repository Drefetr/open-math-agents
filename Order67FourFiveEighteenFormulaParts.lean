import Order67FourFiveEighteenCNF
import Order67SequentialBatchPieces

/-! A list normal form for the archived eighteen-vertex formulas. -/
namespace Erdos151.Order67

open Std.Sat

def eighteenCutCounterClauses (far : Array Nat) (widths : List Nat) : List (CNF.Clause Nat) :=
  (sequentialBatchPieces (rootedCutRequests 5 12 5 far widths) 60).flatMap fun (r, base) =>
    sequentialCounterPieceClauses r base

theorem eighteen_cut_formula_clauses (far : Array Nat) (widths : List Nat) :
    (eighteenCutFormula far widths).clauses.toList =
      (eighteenCutPlainParts far).flatten ++ eighteenCutCounterClauses far widths := by
  unfold eighteenCutFormula rootedCutFormula plainAndSequential eighteenCutCounterClauses
  rw [zeroIndexed_append_clauses_toList, eighteen_cut_plain_parts, zeroIndexed_sequentialBatch_clauses_list]

theorem eighteen_cut_formula_eq_of_parts {far : Array Nat} {widths : List Nat} {raw : CNF Nat} {split : Nat}
    (hPlain : (eighteenCutPlainParts far).flatten = raw.clauses.toList.take split)
    (hCounters : eighteenCutCounterClauses far widths = raw.clauses.toList.drop split) :
    eighteenCutFormula far widths = raw := by
  have h : (eighteenCutFormula far widths).clauses.toList = raw.clauses.toList := by
    rw [eighteen_cut_formula_clauses, hPlain, hCounters, List.take_append_drop]
  exact congrArg CNF.mk (Array.toList_inj.mp h)

end Erdos151.Order67
