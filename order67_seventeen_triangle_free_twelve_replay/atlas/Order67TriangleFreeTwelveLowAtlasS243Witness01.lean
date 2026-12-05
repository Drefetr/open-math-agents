import Order67TriangleFreeTwelveLowAtlasS243Data

/-! Kernel replay of the labeled graph isomorphisms. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace TriangleFreeTwelveS243

theorem part1Checked : part1.all (triangleFreeTwelveCutWitnessCheck outside) = true := by
  decide +kernel

end TriangleFreeTwelveS243
end Erdos151.Order67
