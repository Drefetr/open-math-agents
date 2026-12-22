import Order67ElevenAnchorFiveFourOneOneBlock0
import Order67ElevenAnchorFiveFourOneOneBlock1
import Order67ElevenAnchorFiveFourOneOneBlock2
import Order67ElevenAnchorFiveFourOneOneBlock3
import Order67ElevenAnchorFiveFourOneOneBlock4
import Order67ElevenAnchorFiveFourOneOneBlock5
import Order67ElevenAnchorFiveFourOneOneBlock6
import Order67ElevenAnchorFiveFourOneOneBlock7

/-! Cover every first-mask block for this five-vertex profile. -/

namespace Erdos151.Order67

theorem eleven_five_four_one_one_prefix_empty :
    elevenCompleteRecordCandidates elevenFiveFourAtlasRows 4 ([1,1] ++ List.replicate 9 3) = [] := by
  apply eleven_complete_records_empty_of_prefixes
  intro m hm
  have hmBound : m < 32 := by
    have h := (List.mem_filter.mp hm).1
    exact List.mem_range.mp h
  have hb : m / 4 = 0 ∨ m / 4 = 1 ∨ m / 4 = 2 ∨ m / 4 = 3 ∨ m / 4 = 4 ∨ m / 4 = 5 ∨ m / 4 = 6 ∨ m / 4 = 7 := by omega
  rcases hb with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · exact eleven_five_four_one_one_block0 ⟨m, hmBound⟩ h0 hm
  · exact eleven_five_four_one_one_block1 ⟨m, hmBound⟩ h1 hm
  · exact eleven_five_four_one_one_block2 ⟨m, hmBound⟩ h2 hm
  · exact eleven_five_four_one_one_block3 ⟨m, hmBound⟩ h3 hm
  · exact eleven_five_four_one_one_block4 ⟨m, hmBound⟩ h4 hm
  · exact eleven_five_four_one_one_block5 ⟨m, hmBound⟩ h5 hm
  · exact eleven_five_four_one_one_block6 ⟨m, hmBound⟩ h6 hm
  · exact eleven_five_four_one_one_block7 ⟨m, hmBound⟩ h7 hm

end Erdos151.Order67
