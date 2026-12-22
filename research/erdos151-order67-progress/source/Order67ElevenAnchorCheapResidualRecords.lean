import Order67ElevenAnchorCheapRecords

/-! Residual-replacement pruning after the inexpensive global tests. -/

namespace Erdos151.Order67

def elevenCheapResidualRecordCandidates {z : Nat} (rows : Fin z → Nat)
    (sizes : List Nat) : List (List (Nat × Nat)) :=
  (elevenCheapRecordCandidates rows sizes).filter fun r =>
    elevenResidualReplacementCheck rows (fun k => (elevenRecordAt r k).2)

theorem eleven_complete_record_mem_cheap_residual {z : Nat} (rows : Fin z → Nat)
    (edges : Nat) (sizes : List Nat) (r : List (Nat × Nat))
    (h : r ∈ elevenCompleteRecordCandidates rows edges sizes) :
    r ∈ elevenCheapResidualRecordCandidates rows sizes := by
  have hCheap := eleven_complete_record_mem_cheap rows edges sizes r h
  obtain ⟨_, hCheck⟩ := List.mem_filter.mp h
  simp only [Bool.and_eq_true] at hCheck
  apply List.mem_filter.mpr
  exact ⟨hCheap, hCheck.1.1⟩

theorem eleven_complete_records_empty_of_cheap_residual_empty {z : Nat} (rows : Fin z → Nat)
    (edges : Nat) (sizes : List Nat)
    (h : elevenCheapResidualRecordCandidates rows sizes = []) :
    elevenCompleteRecordCandidates rows edges sizes = [] := by
  cases hr : elevenCompleteRecordCandidates rows edges sizes with
  | nil => rfl
  | cons r rs =>
    have hm : r ∈ elevenCompleteRecordCandidates rows edges sizes := by rw [hr]; simp
    have hc := eleven_complete_record_mem_cheap_residual rows edges sizes r hm
    rw [h] at hc
    simpa using hc

end Erdos151.Order67
