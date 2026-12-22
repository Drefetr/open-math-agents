import Order67ElevenAnchorFiveFourOneTwo

/-! A fourth five-vertex, four-edge residue profile. -/

namespace Erdos151.Order67

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem eleven_five_four_zero_two_pruned :
    elevenCheapResidualRecordCandidates elevenFiveFourAtlasRows ([0,2] ++ List.replicate 9 3) = [] := by
  decide +kernel

theorem eleven_five_four_zero_two_empty :
    elevenCompleteRecordCandidates elevenFiveFourAtlasRows 4 ([0,2] ++ List.replicate 9 3) = [] :=
  eleven_complete_records_empty_of_cheap_residual_empty _ _ _ eleven_five_four_zero_two_pruned

end Erdos151.Order67
