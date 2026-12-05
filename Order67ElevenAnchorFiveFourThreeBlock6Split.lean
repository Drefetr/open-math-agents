import Order67ElevenAnchorFiveFourThreeMask24
import Order67ElevenAnchorFiveFourThreeMask25
import Order67ElevenAnchorFiveFourThreeMask26
import Order67ElevenAnchorFiveFourThreeMask27Split

/-! Combine four individually checked first masks. -/

namespace Erdos151.Order67

theorem eleven_five_four_three_block6 : ∀ m : Fin 32, m.val / 4 = 6 →
    m.val ∈ elevenAnchorChoices elevenFiveFourAtlasRows 1 →
    (elevenPrefixRecordCandidates elevenFiveFourAtlasRows 1 m.val
      ([2,2] ++ List.replicate 8 3)).all (fun r => decide (r ∈ elevenFiveFourThreeRecords)) = true := by
  intro m hb hm
  have hcases : m.val = 24 ∨ m.val = 25 ∨ m.val = 26 ∨ m.val = 27 := by omega
  rcases hcases with h24 | h25 | h26 | h27
  · have hc : 24 ∈ elevenAnchorChoices elevenFiveFourAtlasRows 1 := by simpa [h24] using hm
    simpa [h24] using eleven_five_four_three_mask24 hc
  · have hc : 25 ∈ elevenAnchorChoices elevenFiveFourAtlasRows 1 := by simpa [h25] using hm
    simpa [h25] using eleven_five_four_three_mask25 hc
  · have hc : 26 ∈ elevenAnchorChoices elevenFiveFourAtlasRows 1 := by simpa [h26] using hm
    simpa [h26] using eleven_five_four_three_mask26 hc
  · have hc : 27 ∈ elevenAnchorChoices elevenFiveFourAtlasRows 1 := by simpa [h27] using hm
    simpa [h27] using eleven_five_four_three_mask27 hc

end Erdos151.Order67
