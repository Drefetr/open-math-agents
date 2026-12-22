import Order67TriangleFreeTwelveLowAtlasS243Search
import Order67TriangleFreeTwelveLowAtlasS243Witness00
import Order67TriangleFreeTwelveLowAtlasS243Witness01
import Order67TriangleFreeTwelveLowAtlasS243Witness02
import Order67TriangleFreeTwelveLowAtlasS243Witness03

/-! Assemble the checked rows for one exterior graph. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace TriangleFreeTwelveS243

theorem witnessesChecked : rows.all (triangleFreeTwelveCutWitnessCheck outside) = true := by
  simp only [rows, List.all_append, part0Checked, part1Checked, part2Checked, part3Checked, Bool.true_and]

end TriangleFreeTwelveS243
end Erdos151.Order67
