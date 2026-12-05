import Order67ElevenAnchorFiveFourThreeRecords
import Order67ElevenAnchorTwoPrefixCoverage

/-! One bounded ordered mask-pair coverage check. -/

namespace Erdos151.Order67

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem eleven_five_four_three_mask29_choice24 :
    (elevenTwoPrefixRecordCandidates elevenFiveFourAtlasRows 1 29 2 24
      ([2] ++ List.replicate 8 3)).all (fun r => decide (r ∈ elevenFiveFourThreeRecords)) = true := by
  decide +kernel

end Erdos151.Order67
