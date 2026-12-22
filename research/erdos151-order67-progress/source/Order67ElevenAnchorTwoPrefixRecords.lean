import Order67ElevenAnchorPrefixRecords

/-! A second anchor-mask split for bounded kernel replay. -/

namespace Erdos151.Order67

def elevenTwoPrefixRecordCandidates {z : Nat} (rows : Fin z → Nat)
    (p m q n : Nat) (tail : List Nat) : List (List (Nat × Nat)) :=
  ((elevenSortedAnchorRecords rows (elevenAnchorRecordKey z (q,n)) tail).map
    ((p,m) :: (q,n) :: ·)).filter fun r =>
    (elevenGlobalCoverageCheck (z := z) (fun k => (elevenRecordAt r k).2) &&
      elevenGlobalUniqueCheck rows (fun k => (elevenRecordAt r k).1)
        (fun k => (elevenRecordAt r k).2)) &&
      elevenResidualReplacementCheck rows (fun k => (elevenRecordAt r k).2)

theorem eleven_prefix_records_empty_of_second_prefixes {z : Nat} (rows : Fin z → Nat)
    (p m q : Nat) (tail : List Nat)
    (h : ∀ n ∈ elevenAnchorChoices rows q,
      elevenAnchorRecordKey z (p,m) ≤ elevenAnchorRecordKey z (q,n) →
      elevenTwoPrefixRecordCandidates rows p m q n tail = []) :
    elevenPrefixRecordCandidates rows p m (q :: tail) = [] := by
  cases hr : elevenPrefixRecordCandidates rows p m (q :: tail) with
  | nil => rfl
  | cons r rs =>
    have hm : r ∈ elevenPrefixRecordCandidates rows p m (q :: tail) := by rw [hr]; simp
    obtain ⟨hMapped, hChecks⟩ := List.mem_filter.mp hm
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hMapped
    simp only [elevenSortedAnchorRecords, List.mem_flatMap] at hs
    obtain ⟨n, hnChoice, hnTail⟩ := hs
    have hnAllowed : n ∈ elevenAnchorChoices rows q := (List.mem_filter.mp hnChoice).1
    have hnOrder : elevenAnchorRecordKey z (p,m) ≤ elevenAnchorRecordKey z (q,n) :=
      of_decide_eq_true (List.mem_filter.mp hnChoice).2
    obtain ⟨t, ht, heq⟩ := List.mem_map.mp hnTail
    subst s
    have hBranch : (p,m) :: (q,n) :: t ∈ elevenTwoPrefixRecordCandidates rows p m q n tail := by
      apply List.mem_filter.mpr
      exact ⟨List.mem_map.mpr ⟨t, ht, rfl⟩, hChecks⟩
    rw [h n hnAllowed hnOrder] at hBranch
    simpa using hBranch

end Erdos151.Order67
