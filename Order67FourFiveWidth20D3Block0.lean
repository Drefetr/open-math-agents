import Order67FourFiveWidthCheck
import Order67TriangleFreeAtlasEightLevel3

/-! Checked width inequalities for a block of triangle-free atlas graphs. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 10000

abbrev widthObstructions20_3_0 : Array (FourFiveWidthObstruction 3) := #[.width ⟨1, [(1, {0, 1, 2})], #[0, 0, 0]⟩,
    .width ⟨1, [(1, {2}), (1, {0, 1})], #[0, 0, 0]⟩,
    .width ⟨1, [(1, {2}), (1, {0, 1})], #[0, 0, 0]⟩]

theorem four_five_width_obstructions_20_3_0_checked : ∀ i : Fin 3,
    let neighbors := atlasLevel3Rows[0 + i.val]?.getD #[]
    fourFiveWidthObstructionCheck 16 3 (fourFiveRootWidthBudget 3 56 62 neighbors)
      neighbors (widthObstructions20_3_0[i.val]?.getD (.independent ∅)) = true := by
  decide +kernel

end Erdos151.Order67
