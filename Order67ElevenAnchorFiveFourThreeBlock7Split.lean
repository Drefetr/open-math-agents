import Order67ElevenAnchorFiveFourThreeMask28
import Order67ElevenAnchorFiveFourThreeMask29Choices
import Order67ElevenAnchorFiveFourThreeMask30Choices
import Order67ElevenAnchorFiveFourThreeMask31

/-! Combine four individually checked first masks. -/

namespace Erdos151.Order67

theorem eleven_five_four_three_block7 : ∀ m : Fin 32, m.val / 4 = 7 →
    m.val ∈ elevenAnchorChoices elevenFiveFourAtlasRows 1 →
    (elevenPrefixRecordCandidates elevenFiveFourAtlasRows 1 m.val
      ([2,2] ++ List.replicate 8 3)).all (fun r => decide (r ∈ elevenFiveFourThreeRecords)) = true := by
  intro m hb hm
  have hcases : m.val = 28 ∨ m.val = 29 ∨ m.val = 30 ∨ m.val = 31 := by omega
  rcases hcases with h28 | h29 | h30 | h31
  · have hc : 28 ∈ elevenAnchorChoices elevenFiveFourAtlasRows 1 := by simpa [h28] using hm
    simpa [h28] using eleven_five_four_three_mask28 hc
  · have hc : 29 ∈ elevenAnchorChoices elevenFiveFourAtlasRows 1 := by simpa [h29] using hm
    simpa [h29] using eleven_five_four_three_mask29 hc
  · have hc : 30 ∈ elevenAnchorChoices elevenFiveFourAtlasRows 1 := by simpa [h30] using hm
    simpa [h30] using eleven_five_four_three_mask30 hc
  · have hc : 31 ∈ elevenAnchorChoices elevenFiveFourAtlasRows 1 := by simpa [h31] using hm
    simpa [h31] using eleven_five_four_three_mask31 hc

end Erdos151.Order67
