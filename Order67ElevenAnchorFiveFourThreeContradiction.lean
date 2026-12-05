import Order67ElevenAnchorFiveFourThreeRecords
import Order67ElevenAnchorCompleteRecords

/-! Each listed record fails an actual private-tuple existence check. -/

namespace Erdos151.Order67

theorem eleven_five_four_three_record_not_complete (r : List (Nat × Nat))
    (hr : r ∈ elevenFiveFourThreeRecords) :
    r ∉ elevenCompleteRecordCandidates elevenFiveFourAtlasRows 4
      ([1,2,2] ++ List.replicate 8 3) := by
  intro h
  obtain ⟨_, hCheck⟩ := List.mem_filter.mp h
  simp only [Bool.and_eq_true] at hCheck
  have hFeasible := hCheck.2
  have hLocal := (eleven_all_fin_iff 11 _).mp hFeasible 0
  simp only [elevenFiveFourThreeRecords, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with hA | hB | hC
  · subst r
    have hMask : (fun k => (elevenRecordAt ([(1,27),(2,5),(2,6)] ++ List.replicate 8 (3,0)) k).2) =
        elevenFiveFourMaskA := by funext k; fin_cases k <;> rfl
    change (!(elevenLocalPrivateChoices (n := 1) elevenFiveFourAtlasRows _ 0).isEmpty) = true at hLocal
    rw [hMask, eleven_five_four_mask_a_no_local] at hLocal
    simp at hLocal
  · subst r
    have hMask : (fun k => (elevenRecordAt ([(1,29),(2,3),(2,6)] ++ List.replicate 8 (3,0)) k).2) =
        elevenFiveFourMaskB := by funext k; fin_cases k <;> rfl
    change (!(elevenLocalPrivateChoices (n := 1) elevenFiveFourAtlasRows _ 0).isEmpty) = true at hLocal
    rw [hMask, eleven_five_four_mask_b_no_local] at hLocal
    simp at hLocal
  · subst r
    have hMask : (fun k => (elevenRecordAt ([(1,30),(2,3),(2,5)] ++ List.replicate 8 (3,0)) k).2) =
        elevenFiveFourMaskC := by funext k; fin_cases k <;> rfl
    change (!(elevenLocalPrivateChoices (n := 1) elevenFiveFourAtlasRows _ 0).isEmpty) = true at hLocal
    rw [hMask, eleven_five_four_mask_c_no_local] at hLocal
    simp at hLocal

end Erdos151.Order67
