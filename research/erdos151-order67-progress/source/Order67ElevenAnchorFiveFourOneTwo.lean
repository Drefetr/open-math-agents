import Order67ElevenAnchorCheapResidualRecords

/-! One five-vertex, four-edge residue profile. -/

namespace Erdos151.Order67

def elevenFiveFourAtlasRows : Fin 5 → Nat := fun i => #[6,5,3,16,8][i.val]!

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem eleven_five_four_one_two_pruned :
    elevenCheapResidualRecordCandidates elevenFiveFourAtlasRows ([1,2] ++ List.replicate 9 3) = [] := by
  decide +kernel

theorem eleven_five_four_one_two_empty :
    elevenCompleteRecordCandidates elevenFiveFourAtlasRows 4 ([1,2] ++ List.replicate 9 3) = [] :=
  eleven_complete_records_empty_of_cheap_residual_empty _ _ _ eleven_five_four_one_two_pruned

end Erdos151.Order67
