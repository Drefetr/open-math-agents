import Order67ElevenAnchorPrefixRecords
import Order67ElevenAnchorFiveFourOneTwo

/-! One bounded first-mask block for a five-vertex residue profile. -/

namespace Erdos151.Order67

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem eleven_five_four_one_one_block7 : ∀ m : Fin 32, m.val / 4 = 7 →
    m.val ∈ elevenAnchorChoices elevenFiveFourAtlasRows 1 →
    elevenPrefixRecordCandidates elevenFiveFourAtlasRows 1 m.val ([1] ++ List.replicate 9 3) = [] := by
  decide +kernel

end Erdos151.Order67
