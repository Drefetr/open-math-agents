import Order67ElevenAnchorCatalogueSizes

/-! Arithmetic catalogue for a five-vertex, four-edge residue. -/

namespace Erdos151.Order67

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem eleven_five_four_catalogue_sizes : elevenCatalogueSizeLists 5 4 =
    [[0,2] ++ List.replicate 9 3,
     [1,1] ++ List.replicate 9 3,
     [1,2,2] ++ List.replicate 8 3,
     [1,2] ++ List.replicate 9 3,
     [2,2,2,2] ++ List.replicate 7 3,
     [2,2,2] ++ List.replicate 8 3] := by
  decide +kernel

end Erdos151.Order67
