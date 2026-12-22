import Order67ElevenAnchorCheapResidualRecords

/-! Test the pointwise capacities before computing the private costs. -/
namespace Erdos151.Order67

def elevenDegreePrunedRecords {z : Nat} (rows : Fin z → Nat)
    (sizes : List Nat) : List (List (Nat × Nat)) :=
  (elevenCheapResidualRecordCandidates rows sizes).filter fun records =>
    elevenGlobalDegreeCheck rows (fun k => (elevenRecordAt records k).1)
      (fun k => (elevenRecordAt records k).2)

theorem eleven_complete_record_mem_degree_pruned {z : Nat} (rows : Fin z → Nat)
    {edges : Nat} {sizes : List Nat} {records : List (Nat × Nat)}
    (h : records ∈ elevenCompleteRecordCandidates rows edges sizes) :
    records ∈ elevenDegreePrunedRecords rows sizes := by
  have hResidual := eleven_complete_record_mem_cheap_residual rows edges sizes records h
  have hChecks := (List.mem_filter.mp h).2
  simp only [Bool.and_eq_true, elevenGlobalCandidateCheck] at hChecks
  exact List.mem_filter.mpr ⟨hResidual, hChecks.1.2.1.2⟩

end Erdos151.Order67
