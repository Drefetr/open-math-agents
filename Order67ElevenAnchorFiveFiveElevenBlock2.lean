import Order67ElevenAnchorFiveFiveSmallBlocks

/-! Check the first-anchor masks 16 through 23 for atlas label 11. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem eleven_five_five_11_block_2 : elevenFiveFiveSmallBlockCheck 11 2 = true := by
  decide +kernel

end Erdos151.Order67
