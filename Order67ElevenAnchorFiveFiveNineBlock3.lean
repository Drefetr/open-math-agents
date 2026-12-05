import Order67ElevenAnchorFiveFiveSmallBlocks

/-! Check the first-anchor masks 24 through 31 for atlas label 9. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem eleven_five_five_9_block_3 : elevenFiveFiveSmallBlockCheck 9 3 = true := by
  decide +kernel

end Erdos151.Order67
