import Order67FourFiveSeventeenTriangleFreeTwelveSearch

/-! Kernel checks for the small triangle-free-set extension families. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem seventeen_triangle_free_outside21_a :
    seventeenTriangleFreeOutsideSearch triangleFreeTwelveRows21A (atlasLevel5Rows[1]?.getD #[])
      [4, 4, 4, 4, 4] = false := by
  decide +kernel

theorem seventeen_triangle_free_outside21_b :
    seventeenTriangleFreeOutsideSearch triangleFreeTwelveRows21B (atlasLevel5Rows[1]?.getD #[])
      [4, 4, 4, 4, 4] = false := by
  decide +kernel

end Erdos151.Order67
