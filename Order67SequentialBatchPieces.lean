import Order67SequentialLRAT

/-! Separate the exported counter suffix into its numbered requests. -/
namespace Erdos151.Order67

open Std.Sat

/-- The requests in export order, each paired with the base of its fresh variables. -/
def sequentialBatchPieces : List SequentialRequest → Nat → List (SequentialRequest × Nat)
  | [], _ => []
  | r :: rs, base => (r, base) :: sequentialBatchPieces rs (base + sequentialFresh r.input.length r.bound)

theorem zeroIndexed_append_clauses_toList (a b : CNF Nat) :
    (zeroIndexed ⟨a.clauses ++ b.clauses⟩).clauses.toList =
      (zeroIndexed a).clauses.toList ++ (zeroIndexed b).clauses.toList := by
  simp [zeroIndexed, Array.map_append]

/-- Numbering each request separately and concatenating the pieces produces
exactly the clauses in the zero-indexed counter suffix. -/
theorem zeroIndexed_sequentialBatch_clauses_pieces (requests : List SequentialRequest) (base : Nat) :
    (zeroIndexed (sequentialBatch requests base)).clauses.toList =
      (sequentialBatchPieces requests base).flatMap fun (r, offset) =>
        (zeroIndexed (guardedSequential r offset)).clauses.toList := by
  induction requests generalizing base with
  | nil => simp [zeroIndexed, sequentialBatch, sequentialBatchPieces]
  | cons r rs ih =>
    simp only [sequentialBatch, sequentialBatchPieces, List.flatMap_cons,
      zeroIndexed_append_clauses_toList, ih]

/-- The zero-indexed plain clauses precede the zero-indexed counter pieces. -/
theorem zeroIndexed_plainAndSequential_clauses_pieces (plain : CNF Nat)
    (requests : List SequentialRequest) (base : Nat) :
    (zeroIndexed (plainAndSequential plain requests base)).clauses.toList =
      (zeroIndexed plain).clauses.toList ++
        (sequentialBatchPieces requests base).flatMap fun (r, offset) =>
          (zeroIndexed (guardedSequential r offset)).clauses.toList := by
  rw [plainAndSequential, zeroIndexed_append_clauses_toList, zeroIndexed_sequentialBatch_clauses_pieces]

/-- The same numbered request in list form, avoiding nested array maps during reduction. -/
def sequentialCounterPieceClauses (req : SequentialRequest) (base : Nat) : List (CNF.Clause Nat) :=
  (sequentialAtMost req.input req.bound).clauses.toList.map fun row =>
    let numbered := row.map fun l => (sequentialVarId base req.bound l.1 - 1, l.2)
    match req.guard with
    | none => numbered
    | some g => (g.1 - 1, !g.2) :: numbered

theorem zeroIndexed_guardedSequential_clauses_list (req : SequentialRequest) (base : Nat) :
    (zeroIndexed (guardedSequential req base)).clauses.toList = sequentialCounterPieceClauses req base := by
  cases h : req.guard <;>
    simp only [sequentialCounterPieceClauses, guardedSequential, sequentialDimacsAtMost, zeroIndexed,
      h, Array.toList_map, List.map_map] <;>
    apply List.map_congr_left
  all_goals
    intro row _
    simp only [Function.comp_apply]
    first
    | rw [List.map_map]
    | rw [List.map_cons, List.map_map]
  all_goals rfl

theorem zeroIndexed_sequentialBatch_clauses_list (requests : List SequentialRequest) (base : Nat) :
    (zeroIndexed (sequentialBatch requests base)).clauses.toList =
      (sequentialBatchPieces requests base).flatMap fun (r, offset) => sequentialCounterPieceClauses r offset := by
  rw [zeroIndexed_sequentialBatch_clauses_pieces]
  simp only [zeroIndexed_guardedSequential_clauses_list]

end Erdos151.Order67
