import Order67TriangleFreeTwelveLowAtlasS211Data

/-! Kernel replay of the labeled graph isomorphisms. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace TriangleFreeTwelveS211

theorem part0Checked : part0.all (triangleFreeTwelveCutWitnessCheck outside) = true := by
  decide +kernel

end TriangleFreeTwelveS211
end Erdos151.Order67
