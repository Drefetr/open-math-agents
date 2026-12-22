import Order67ElevenAnchorFiveFourOneTwo

/-! A second five-vertex, four-edge residue profile. -/

namespace Erdos151.Order67

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem eleven_five_four_two_two_two_pruned :
    elevenCheapResidualRecordCandidates elevenFiveFourAtlasRows ([2,2,2] ++ List.replicate 8 3) = [] := by
  decide +kernel

theorem eleven_five_four_two_two_two_empty :
    elevenCompleteRecordCandidates elevenFiveFourAtlasRows 4 ([2,2,2] ++ List.replicate 8 3) = [] :=
  eleven_complete_records_empty_of_cheap_residual_empty _ _ _ eleven_five_four_two_two_two_pruned

end Erdos151.Order67
