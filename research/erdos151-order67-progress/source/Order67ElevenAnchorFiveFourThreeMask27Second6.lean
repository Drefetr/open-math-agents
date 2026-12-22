import Order67ElevenAnchorTwoPrefixCoverage
import Order67ElevenAnchorFiveFourThreeRecords

/-! One second-mask coverage block for first mask 27. -/

namespace Erdos151.Order67

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem eleven_five_four_three_mask27_second6 : ∀ n : Fin 32, n.val / 4 = 6 →
    n.val ∈ elevenAnchorChoices elevenFiveFourAtlasRows 2 →
    elevenAnchorRecordKey 5 (1,27) ≤ elevenAnchorRecordKey 5 (2,n.val) →
    (elevenTwoPrefixRecordCandidates elevenFiveFourAtlasRows 1 27 2 n.val
      ([2] ++ List.replicate 8 3)).all (fun r => decide (r ∈ elevenFiveFourThreeRecords)) = true := by
  decide +kernel

end Erdos151.Order67
