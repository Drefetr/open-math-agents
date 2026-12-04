import Order67ElevenAnchorPackedCuts

namespace Erdos151.Order67

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem eleven_packed_cuts_valid_5_4 : elevenCuts5C4.all (elevenPackedCutValid elevenCutRows5C4) = true := by decide +kernel

theorem eleven_packed_cuts_valid_5_5 : elevenCuts5C5.all (elevenPackedCutValid elevenCutRows5C5) = true := by decide +kernel

theorem eleven_packed_cuts_valid_5_7 : elevenCuts5C7.all (elevenPackedCutValid elevenCutRows5C7) = true := by decide +kernel

theorem eleven_packed_cuts_valid_5_8 : elevenCuts5C8.all (elevenPackedCutValid elevenCutRows5C8) = true := by decide +kernel

theorem eleven_packed_cuts_valid_5_9 : elevenCuts5C9.all (elevenPackedCutValid elevenCutRows5C9) = true := by decide +kernel

theorem eleven_packed_cuts_valid_5_10 : elevenCuts5C10.all (elevenPackedCutValid elevenCutRows5C10) = true := by decide +kernel

theorem eleven_packed_cuts_valid_5_11 : elevenCuts5C11.all (elevenPackedCutValid elevenCutRows5C11) = true := by decide +kernel

theorem eleven_packed_cuts_valid_5_13 : elevenCuts5C13.all (elevenPackedCutValid elevenCutRows5C13) = true := by decide +kernel

end Erdos151.Order67
