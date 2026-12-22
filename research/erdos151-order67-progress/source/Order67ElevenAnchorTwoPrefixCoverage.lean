import Order67ElevenAnchorTwoPrefixRecords

/-! Transfer a second-prefix finite cover to a first-prefix branch. -/

namespace Erdos151.Order67

theorem eleven_prefix_record_mem_of_second_cover {z : Nat} (rows : Fin z → Nat)
    (p m q : Nat) (tail : List Nat) (allowed : List (List (Nat × Nat)))
    (h : ∀ n ∈ elevenAnchorChoices rows q,
      elevenAnchorRecordKey z (p,m) ≤ elevenAnchorRecordKey z (q,n) →
      ∀ r ∈ elevenTwoPrefixRecordCandidates rows p m q n tail, r ∈ allowed)
    (r : List (Nat × Nat)) (hr : r ∈ elevenPrefixRecordCandidates rows p m (q :: tail)) :
    r ∈ allowed := by
  obtain ⟨hMapped, hChecks⟩ := List.mem_filter.mp hr
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hMapped
  simp only [elevenSortedAnchorRecords, List.mem_flatMap] at hs
  obtain ⟨n, hnChoice, hnTail⟩ := hs
  have hnAllowed : n ∈ elevenAnchorChoices rows q := (List.mem_filter.mp hnChoice).1
  have hnOrder : elevenAnchorRecordKey z (p,m) ≤ elevenAnchorRecordKey z (q,n) :=
    of_decide_eq_true (List.mem_filter.mp hnChoice).2
  obtain ⟨t, ht, heq⟩ := List.mem_map.mp hnTail
  subst s
  apply h n hnAllowed hnOrder
  apply List.mem_filter.mpr
  exact ⟨List.mem_map.mpr ⟨t, ht, rfl⟩, hChecks⟩

end Erdos151.Order67
