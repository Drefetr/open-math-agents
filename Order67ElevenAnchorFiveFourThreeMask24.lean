import Order67ElevenAnchorFiveFourThreeRecords

/-! One bounded first-mask coverage check. -/

namespace Erdos151.Order67

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem eleven_five_four_three_mask24 :
    24 ∈ elevenAnchorChoices elevenFiveFourAtlasRows 1 →
    (elevenPrefixRecordCandidates elevenFiveFourAtlasRows 1 24
      ([2,2] ++ List.replicate 8 3)).all (fun r => decide (r ∈ elevenFiveFourThreeRecords)) = true := by
  decide +kernel

end Erdos151.Order67
