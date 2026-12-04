import Order67ElevenAnchorCatalogueSizes

/-! Arithmetic catalogue for a four-vertex, three-edge residue. -/

namespace Erdos151.Order67

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem eleven_four_three_catalogue_sizes : elevenCatalogueSizeLists 4 3 =
    [[1] ++ List.replicate 10 3, [2,2] ++ List.replicate 9 3] := by
  decide +kernel

end Erdos151.Order67
