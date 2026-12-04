import Order67ElevenAnchorCompleteRecords

/-! Cheap necessary conditions can be checked before the local tuple minima. -/

namespace Erdos151.Order67

def elevenCheapRecordCandidates {z : Nat} (rows : Fin z → Nat)
    (sizes : List Nat) : List (List (Nat × Nat)) :=
  (elevenSortedAnchorRecords rows 0 sizes).filter fun r =>
    elevenGlobalCoverageCheck (z := z) (fun k => (elevenRecordAt r k).2) &&
    elevenGlobalUniqueCheck rows (fun k => (elevenRecordAt r k).1)
      (fun k => (elevenRecordAt r k).2)

theorem eleven_complete_record_mem_cheap {z : Nat} (rows : Fin z → Nat)
    (edges : Nat) (sizes : List Nat) (r : List (Nat × Nat))
    (h : r ∈ elevenCompleteRecordCandidates rows edges sizes) :
    r ∈ elevenCheapRecordCandidates rows sizes := by
  obtain ⟨hSorted, hCheck⟩ := List.mem_filter.mp h
  simp only [Bool.and_eq_true] at hCheck
  obtain ⟨⟨_, hGlobal⟩, _⟩ := hCheck
  simp only [elevenGlobalCandidateCheck, Bool.and_eq_true] at hGlobal
  apply List.mem_filter.mpr
  refine ⟨hSorted, ?_⟩
  simp only [Bool.and_eq_true]
  exact ⟨hGlobal.1.1.1, hGlobal.1.1.2⟩

theorem eleven_complete_records_empty_of_cheap_empty {z : Nat} (rows : Fin z → Nat)
    (edges : Nat) (sizes : List Nat)
    (h : elevenCheapRecordCandidates rows sizes = []) :
    elevenCompleteRecordCandidates rows edges sizes = [] := by
  cases hr : elevenCompleteRecordCandidates rows edges sizes with
  | nil => rfl
  | cons r rs =>
    have hm : r ∈ elevenCompleteRecordCandidates rows edges sizes := by rw [hr]; simp
    have hc := eleven_complete_record_mem_cheap rows edges sizes r hm
    rw [h] at hc
    simpa using hc

end Erdos151.Order67
