import Order67ElevenAnchorPrefixRecords

/-! Transfer a finite prefix cover to the complete record list. -/

namespace Erdos151.Order67

theorem eleven_complete_record_mem_of_prefix_cover {z : Nat} (rows : Fin z → Nat)
    (edges p : Nat) (tail : List Nat) (allowed : List (List (Nat × Nat)))
    (h : ∀ m ∈ elevenAnchorChoices rows p,
      ∀ r ∈ elevenPrefixRecordCandidates rows p m tail, r ∈ allowed)
    (r : List (Nat × Nat))
    (hr : r ∈ elevenCompleteRecordCandidates rows edges (p :: tail)) : r ∈ allowed := by
  have hc := eleven_complete_record_mem_cheap_residual rows edges (p :: tail) r hr
  obtain ⟨hCheap, hResidual⟩ := List.mem_filter.mp hc
  obtain ⟨hSorted, hCheapChecks⟩ := List.mem_filter.mp hCheap
  simp only [Bool.and_eq_true] at hCheapChecks
  simp only [elevenSortedAnchorRecords, List.mem_flatMap] at hSorted
  obtain ⟨m, hmChoice, hTail⟩ := hSorted
  have hmAllowed : m ∈ elevenAnchorChoices rows p := (List.mem_filter.mp hmChoice).1
  apply h m hmAllowed r
  apply List.mem_filter.mpr
  refine ⟨hTail, ?_⟩
  simp only [Bool.and_eq_true]
  exact ⟨hCheapChecks, hResidual⟩

end Erdos151.Order67
