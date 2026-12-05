import Order67TriangleFreeTwelveLowAtlasS215Data

/-! Coverage of all exact rooted cuts on this exterior. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace TriangleFreeTwelveS215

theorem cutsChecked :
    triangleFreeTwelveRootRowsCovered far outside budget (rows.map TriangleFreeTwelveCutWitness.masks) = true := by
  decide +kernel

end TriangleFreeTwelveS215
end Erdos151.Order67
