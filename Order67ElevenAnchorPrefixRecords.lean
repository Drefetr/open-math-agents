import Order67ElevenAnchorCheapResidualRecords

/-! Split residual-pruned records by the first anchor mask. -/

namespace Erdos151.Order67

def elevenPrefixRecordCandidates {z : Nat} (rows : Fin z → Nat)
    (p m : Nat) (tail : List Nat) : List (List (Nat × Nat)) :=
  ((elevenSortedAnchorRecords rows (elevenAnchorRecordKey z (p,m)) tail).map ((p,m) :: ·)).filter fun r =>
    (elevenGlobalCoverageCheck (z := z) (fun k => (elevenRecordAt r k).2) &&
      elevenGlobalUniqueCheck rows (fun k => (elevenRecordAt r k).1)
        (fun k => (elevenRecordAt r k).2)) &&
      elevenResidualReplacementCheck rows (fun k => (elevenRecordAt r k).2)

theorem eleven_complete_records_empty_of_prefixes {z : Nat} (rows : Fin z → Nat)
    (edges p : Nat) (tail : List Nat)
    (h : ∀ m ∈ elevenAnchorChoices rows p, elevenPrefixRecordCandidates rows p m tail = []) :
    elevenCompleteRecordCandidates rows edges (p :: tail) = [] := by
  cases hr : elevenCompleteRecordCandidates rows edges (p :: tail) with
  | nil => rfl
  | cons r rs =>
    have hm : r ∈ elevenCompleteRecordCandidates rows edges (p :: tail) := by rw [hr]; simp
    have hc := eleven_complete_record_mem_cheap_residual rows edges (p :: tail) r hm
    obtain ⟨hCheap, hResidual⟩ := List.mem_filter.mp hc
    obtain ⟨hSorted, hCheapChecks⟩ := List.mem_filter.mp hCheap
    simp only [Bool.and_eq_true] at hCheapChecks
    simp only [elevenSortedAnchorRecords, List.mem_flatMap] at hSorted
    obtain ⟨m, hmChoice, hTail⟩ := hSorted
    have hmAllowed : m ∈ elevenAnchorChoices rows p := (List.mem_filter.mp hmChoice).1
    have hBranch : r ∈ elevenPrefixRecordCandidates rows p m tail := by
      apply List.mem_filter.mpr
      refine ⟨hTail, ?_⟩
      simp only [Bool.and_eq_true]
      exact ⟨hCheapChecks, hResidual⟩
    rw [h m hmAllowed] at hBranch
    simpa using hBranch

end Erdos151.Order67
