import Order67ElevenAnchorPackedCuts

namespace Erdos151.Order67

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem eleven_packed_cuts_valid_4_4 : elevenCuts4C4.all (elevenPackedCutValid elevenCutRows4C4) = true := by decide +kernel

theorem eleven_packed_cuts_valid_4_5 : elevenCuts4C5.all (elevenPackedCutValid elevenCutRows4C5) = true := by decide +kernel

theorem eleven_packed_cuts_valid_4_6 : elevenCuts4C6.all (elevenPackedCutValid elevenCutRows4C6) = true := by decide +kernel

end Erdos151.Order67
