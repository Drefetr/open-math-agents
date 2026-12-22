import Order67ElevenAnchorPrefixCoverage
import Order67ElevenAnchorFiveFourThreeContradiction
import Order67ElevenAnchorFiveFourThreeBlock0
import Order67ElevenAnchorFiveFourThreeBlock1
import Order67ElevenAnchorFiveFourThreeBlock2
import Order67ElevenAnchorFiveFourThreeBlock3
import Order67ElevenAnchorFiveFourThreeBlock4
import Order67ElevenAnchorFiveFourThreeBlock5
import Order67ElevenAnchorFiveFourThreeBlock6Split
import Order67ElevenAnchorFiveFourThreeBlock7Split

/-! All complete records for the remaining five-vertex profile are impossible. -/

namespace Erdos151.Order67

theorem eleven_five_four_one_two_two_empty :
    elevenCompleteRecordCandidates elevenFiveFourAtlasRows 4 ([1,2,2] ++ List.replicate 8 3) = [] := by
  cases hr : elevenCompleteRecordCandidates elevenFiveFourAtlasRows 4 ([1,2,2] ++ List.replicate 8 3) with
  | nil => rfl
  | cons r rs =>
    have hm : r ∈ elevenCompleteRecordCandidates elevenFiveFourAtlasRows 4 ([1,2,2] ++ List.replicate 8 3) := by rw [hr]; simp
    have hAllowed : r ∈ elevenFiveFourThreeRecords := by
      apply eleven_complete_record_mem_of_prefix_cover elevenFiveFourAtlasRows 4 1
        ([2,2] ++ List.replicate 8 3) elevenFiveFourThreeRecords
      · intro m hm t ht
        have hmBound : m < 32 := by
          have h := (List.mem_filter.mp hm).1
          exact List.mem_range.mp h
        have hb : m / 4 = 0 ∨ m / 4 = 1 ∨ m / 4 = 2 ∨ m / 4 = 3 ∨ m / 4 = 4 ∨ m / 4 = 5 ∨ m / 4 = 6 ∨ m / 4 = 7 := by omega
        have hAll : (elevenPrefixRecordCandidates elevenFiveFourAtlasRows 1 m
            ([2,2] ++ List.replicate 8 3)).all (fun r => decide (r ∈ elevenFiveFourThreeRecords)) = true := by
          rcases hb with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
          · exact eleven_five_four_three_block0 ⟨m, hmBound⟩ h0 hm
          · exact eleven_five_four_three_block1 ⟨m, hmBound⟩ h1 hm
          · exact eleven_five_four_three_block2 ⟨m, hmBound⟩ h2 hm
          · exact eleven_five_four_three_block3 ⟨m, hmBound⟩ h3 hm
          · exact eleven_five_four_three_block4 ⟨m, hmBound⟩ h4 hm
          · exact eleven_five_four_three_block5 ⟨m, hmBound⟩ h5 hm
          · exact eleven_five_four_three_block6 ⟨m, hmBound⟩ h6 hm
          · exact eleven_five_four_three_block7 ⟨m, hmBound⟩ h7 hm
        exact of_decide_eq_true ((List.all_eq_true.mp hAll) t ht)
      · exact hm
    exact (eleven_five_four_three_record_not_complete r hAllowed hm).elim

end Erdos151.Order67
