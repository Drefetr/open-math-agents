import Order67ElevenAnchorFiveFourThreeRecords

/-! Exact size-two anchor choices for the five-vertex atlas residue. -/

namespace Erdos151.Order67

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem eleven_five_four_size_two_choices :
    elevenAnchorChoices elevenFiveFourAtlasRows 2 = [0,1,2,3,4,5,6,8,16,24] := by
  decide +kernel

end Erdos151.Order67
