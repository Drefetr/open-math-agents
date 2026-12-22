import Order67ElevenAnchorFiveFourThreeMask27Second0
import Order67ElevenAnchorFiveFourThreeMask27Second1
import Order67ElevenAnchorFiveFourThreeMask27Second2
import Order67ElevenAnchorFiveFourThreeMask27Second3
import Order67ElevenAnchorFiveFourThreeMask27Second4
import Order67ElevenAnchorFiveFourThreeMask27Second5
import Order67ElevenAnchorFiveFourThreeMask27Second6
import Order67ElevenAnchorFiveFourThreeMask27Second7

/-! Cover the second-mask branches for first mask 27. -/

namespace Erdos151.Order67

theorem eleven_five_four_three_mask27 :
    27 ∈ elevenAnchorChoices elevenFiveFourAtlasRows 1 →
    (elevenPrefixRecordCandidates elevenFiveFourAtlasRows 1 27
      ([2,2] ++ List.replicate 8 3)).all (fun r => decide (r ∈ elevenFiveFourThreeRecords)) = true := by
  intro hm
  apply List.all_eq_true.mpr
  intro r hr
  apply decide_eq_true
  apply eleven_prefix_record_mem_of_second_cover elevenFiveFourAtlasRows 1 27 2
    ([2] ++ List.replicate 8 3) elevenFiveFourThreeRecords
  · intro n hn hOrder t ht
    have hnBound : n < 32 := by
      have h := (List.mem_filter.mp hn).1
      exact List.mem_range.mp h
    have hb : n / 4 = 0 ∨ n / 4 = 1 ∨ n / 4 = 2 ∨ n / 4 = 3 ∨ n / 4 = 4 ∨ n / 4 = 5 ∨ n / 4 = 6 ∨ n / 4 = 7 := by omega
    have hAll : (elevenTwoPrefixRecordCandidates elevenFiveFourAtlasRows 1 27 2 n
        ([2] ++ List.replicate 8 3)).all (fun r => decide (r ∈ elevenFiveFourThreeRecords)) = true := by
      rcases hb with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
      · exact eleven_five_four_three_mask27_second0 ⟨n, hnBound⟩ h0 hn hOrder
      · exact eleven_five_four_three_mask27_second1 ⟨n, hnBound⟩ h1 hn hOrder
      · exact eleven_five_four_three_mask27_second2 ⟨n, hnBound⟩ h2 hn hOrder
      · exact eleven_five_four_three_mask27_second3 ⟨n, hnBound⟩ h3 hn hOrder
      · exact eleven_five_four_three_mask27_second4 ⟨n, hnBound⟩ h4 hn hOrder
      · exact eleven_five_four_three_mask27_second5 ⟨n, hnBound⟩ h5 hn hOrder
      · exact eleven_five_four_three_mask27_second6 ⟨n, hnBound⟩ h6 hn hOrder
      · exact eleven_five_four_three_mask27_second7 ⟨n, hnBound⟩ h7 hn hOrder
    exact of_decide_eq_true ((List.all_eq_true.mp hAll) t ht)
  · exact hr

end Erdos151.Order67
