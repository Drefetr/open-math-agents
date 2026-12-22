import Order67FourFiveWidthCheck
import Order67TriangleFreeAtlasEightLevel6

/-! Checked width inequalities for a block of triangle-free atlas graphs. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 10000

abbrev widthObstructions23_6_16 : Array (FourFiveWidthObstruction 6) := #[.width ⟨1, [(1, {0, 2, 5}), (1, {1, 3, 4})], #[0, 0, 0, 0, 0, 0]⟩,
    .width ⟨3, [(3, {0, 5}), (1, {1, 2, 3}), (1, {1, 2, 4}), (1, {1, 3, 4}), (1, {2, 3, 4})], #[0, 0, 0, 0, 0, 0]⟩,
    .width ⟨1, [(1, {0, 2, 5}), (1, {1, 3, 4})], #[0, 0, 0, 0, 0, 0]⟩,
    .width ⟨1, [(1, {0, 3, 4}), (1, {1, 2, 5})], #[0, 0, 0, 0, 0, 0]⟩,
    .width ⟨1, [(1, {0, 3, 4}), (1, {1, 2, 5})], #[0, 0, 0, 0, 0, 0]⟩,
    .width ⟨1, [(1, {0, 1, 5}), (1, {2, 3, 4})], #[0, 0, 0, 0, 0, 0]⟩,
    .width ⟨3, [(3, {3, 5}), (1, {0, 1, 2}), (1, {0, 1, 4}), (1, {0, 2, 4}), (1, {1, 2, 4})], #[0, 0, 0, 0, 0, 0]⟩,
    .width ⟨1, [(1, {0, 4, 5}), (1, {1, 2, 3})], #[0, 0, 0, 0, 0, 0]⟩,
    .width ⟨1, [(1, {0, 4, 5}), (1, {1, 2, 3})], #[0, 0, 0, 0, 0, 0]⟩,
    .width ⟨1, [(1, {0, 4, 5}), (1, {1, 2, 3})], #[0, 0, 0, 0, 0, 0]⟩,
    .width ⟨1, [(1, {0, 1, 5}), (1, {2, 3, 4})], #[0, 0, 0, 0, 0, 0]⟩,
    .width ⟨1, [(1, {0, 1, 5}), (1, {2, 3, 4})], #[0, 0, 0, 0, 0, 0]⟩,
    .width ⟨1, [(1, {0, 2, 5}), (1, {1, 3, 4})], #[0, 0, 0, 0, 0, 0]⟩,
    .width ⟨3, [(3, {0, 5}), (1, {1, 2, 3}), (1, {1, 2, 4}), (1, {1, 3, 4}), (1, {2, 3, 4})], #[0, 0, 0, 0, 0, 0]⟩,
    .width ⟨3, [(3, {4, 5}), (1, {0, 1, 2}), (1, {0, 1, 3}), (1, {0, 2, 3}), (1, {1, 2, 3})], #[0, 0, 0, 0, 0, 0]⟩,
    .width ⟨1, [(1, {0, 2, 5}), (1, {1, 3, 4})], #[0, 0, 0, 0, 0, 0]⟩]

theorem four_five_width_obstructions_23_6_16_checked : ∀ i : Fin 16,
    let neighbors := atlasLevel6Rows[16 + i.val]?.getD #[]
    fourFiveWidthObstructionCheck 16 6 (fourFiveRootWidthBudget 6 56 89 neighbors)
      neighbors (widthObstructions23_6_16[i.val]?.getD (.independent ∅)) = true := by
  decide +kernel

end Erdos151.Order67
