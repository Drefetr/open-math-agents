import Order67FourFiveWidthCheck
import Order67TriangleFreeAtlasEightLevel5

/-! Checked width inequalities for a block of triangle-free atlas graphs. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 10000

abbrev widthObstructions19_5_0 : Array (FourFiveWidthObstruction 5) := #[.independent {0, 1, 2, 3, 4},
    .width ⟨1, [(1, {0}), (1, {1}), (1, {2}), (1, {3}), (1, {4})], #[0, 0, 0, 0, 0]⟩,
    .width ⟨1, [(1, {0}), (1, {1}), (1, {2}), (1, {3}), (1, {4})], #[0, 0, 0, 0, 0]⟩,
    .width ⟨1, [(1, {0}), (1, {1}), (1, {2}), (1, {3}), (1, {4})], #[0, 0, 0, 0, 0]⟩,
    .width ⟨1, [(1, {2}), (1, {3}), (1, {0, 1, 4})], #[0, 0, 0, 0, 0]⟩,
    .width ⟨1, [(1, {2, 3}), (1, {0, 1, 4})], #[0, 0, 0, 0, 0]⟩,
    .width ⟨1, [(1, {0}), (1, {4}), (1, {1, 2, 3})], #[0, 0, 0, 0, 0]⟩,
    .width ⟨1, [(1, {1}), (1, {4}), (1, {0, 2, 3})], #[0, 0, 0, 0, 0]⟩,
    .width ⟨1, [(1, {2, 3}), (1, {0, 1, 4})], #[0, 0, 0, 0, 0]⟩,
    .width ⟨2, [(1, {0, 3}), (1, {0, 4}), (1, {1, 2}), (1, {1, 4}), (1, {2, 3})], #[0, 0, 0, 0, 0]⟩,
    .width ⟨1, [(1, {0, 4}), (1, {1, 2, 3})], #[0, 0, 0, 0, 0]⟩,
    .width ⟨1, [(1, {1, 4}), (1, {0, 2, 3})], #[0, 0, 0, 0, 0]⟩,
    .width ⟨3, [(3, {4}), (1, {0, 1, 2}), (1, {0, 1, 3}), (1, {0, 2, 3}), (1, {1, 2, 3})], #[0, 0, 0, 0, 0]⟩,
    .width ⟨1, [(1, {3, 4}), (1, {0, 1, 2})], #[0, 0, 0, 0, 0]⟩]

theorem four_five_width_obstructions_19_5_0_checked : ∀ i : Fin 14,
    let neighbors := atlasLevel5Rows[0 + i.val]?.getD #[]
    fourFiveWidthObstructionCheck 13 5 (fourFiveRootWidthBudget 5 33 55 neighbors)
      neighbors (widthObstructions19_5_0[i.val]?.getD (.independent ∅)) = true := by
  decide +kernel

end Erdos151.Order67
