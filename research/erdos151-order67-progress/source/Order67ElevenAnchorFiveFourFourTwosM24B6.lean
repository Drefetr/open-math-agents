import Order67ElevenAnchorTwoPrefixRecords
import Order67ElevenAnchorFiveFourChoices

/-! One bounded second-mask block for the four-size-two profile. -/

namespace Erdos151.Order67

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem eleven_five_four_four_twos_m24_b6 : ∀ n : Fin 32, n.val / 4 = 6 →
    n.val ∈ elevenAnchorChoices elevenFiveFourAtlasRows 2 →
    elevenAnchorRecordKey 5 (2,24) ≤ elevenAnchorRecordKey 5 (2,n.val) →
    elevenTwoPrefixRecordCandidates elevenFiveFourAtlasRows 2 24 2 n.val
      ([2,2] ++ List.replicate 7 3) = [] := by
  decide +kernel

end Erdos151.Order67
