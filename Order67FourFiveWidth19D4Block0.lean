import Order67FourFiveWidthCheck
import Order67TriangleFreeAtlasEightLevel4

/-! Checked width inequalities for a block of triangle-free atlas graphs. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 10000

abbrev widthObstructions19_4_0 : Array (FourFiveWidthObstruction 4) := #[.width ⟨3, [(1, {0, 1, 2}), (1, {0, 1, 3}), (1, {0, 2, 3}), (1, {1, 2, 3})], #[0, 0, 0, 0]⟩,
    .width ⟨1, [(1, {2}), (1, {0, 1, 3})], #[0, 0, 0, 0]⟩,
    .width ⟨1, [(1, {3}), (1, {0, 1, 2})], #[0, 0, 0, 0]⟩,
    .width ⟨1, [(1, {0, 2}), (1, {1, 3})], #[0, 0, 0, 0]⟩,
    .width ⟨1, [(1, {0, 3}), (1, {1, 2})], #[0, 0, 0, 0]⟩,
    .width ⟨1, [(1, {0, 3}), (1, {1, 2})], #[0, 0, 0, 0]⟩,
    .width ⟨1, [(1, {3}), (1, {0, 1, 2})], #[0, 0, 0, 0]⟩]

theorem four_five_width_obstructions_19_4_0_checked : ∀ i : Fin 7,
    let neighbors := atlasLevel4Rows[0 + i.val]?.getD #[]
    fourFiveWidthObstructionCheck 14 4 (fourFiveRootWidthBudget 4 39 55 neighbors)
      neighbors (widthObstructions19_4_0[i.val]?.getD (.independent ∅)) = true := by
  decide +kernel

end Erdos151.Order67
