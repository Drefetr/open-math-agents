import Order67ElevenAnchorFiveFourThreeRecords

/-! One bounded first-mask coverage block for the three-record profile. -/

namespace Erdos151.Order67

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem eleven_five_four_three_block4 : ∀ m : Fin 32, m.val / 4 = 4 →
    m.val ∈ elevenAnchorChoices elevenFiveFourAtlasRows 1 →
    (elevenPrefixRecordCandidates elevenFiveFourAtlasRows 1 m.val
      ([2,2] ++ List.replicate 8 3)).all (fun r => decide (r ∈ elevenFiveFourThreeRecords)) = true := by
  decide +kernel

end Erdos151.Order67
