import Order67ElevenAnchorFiveFive

namespace Erdos151.Order67

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem eleven_five_five_check_11_large :
    elevenFiveFiveSearch (elevenAtlasResidualRow (z := 5) (atlasLevel5Rows[11]?.getD #[]))
      ([2, 2, 2, 2] ++ List.replicate 7 3) = false := by
  decide +kernel

end Erdos151.Order67
