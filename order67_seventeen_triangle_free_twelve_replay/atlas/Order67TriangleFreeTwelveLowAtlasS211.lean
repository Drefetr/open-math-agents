import Order67TriangleFreeTwelveLowAtlasS211Search
import Order67TriangleFreeTwelveLowAtlasS211Witness00

/-! Assemble the checked rows for one exterior graph. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace TriangleFreeTwelveS211

theorem witnessesChecked : rows.all (triangleFreeTwelveCutWitnessCheck outside) = true := by
  simp only [rows, List.all_append, part0Checked, Bool.true_and]

end TriangleFreeTwelveS211
end Erdos151.Order67
