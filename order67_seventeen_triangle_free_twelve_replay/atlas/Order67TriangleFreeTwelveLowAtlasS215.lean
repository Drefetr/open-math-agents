import Order67TriangleFreeTwelveLowAtlasS215Search

/-! Assemble the checked rows for one exterior graph. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace TriangleFreeTwelveS215

theorem witnessesChecked : rows.all (triangleFreeTwelveCutWitnessCheck outside) = true := by
  rfl

end TriangleFreeTwelveS215
end Erdos151.Order67
