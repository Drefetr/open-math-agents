import Order67FourFiveWidthCheck
import Order67TriangleFreeAtlasEightLevel7

/-! Checked width inequalities for a block of triangle-free atlas graphs. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 10000

abbrev widthObstructions22_7_96 : Array (FourFiveWidthObstruction 7) := #[.width ⟨1, [(1, {0}), (1, {1}), (1, {2}), (1, {3}), (1, {4}), (1, {5}), (1, {6})], #[0, 0, 0, 0, 0, 0, 0]⟩,
    .width ⟨1, [(1, {0}), (1, {1}), (1, {4}), (1, {5}), (1, {2, 3, 6})], #[0, 0, 0, 0, 0, 0, 0]⟩,
    .independent {0, 1, 2, 4, 5},
    .independent {0, 1, 2, 3, 4},
    .independent {0, 1, 2, 3, 4},
    .independent {0, 1, 2, 3, 4},
    .width ⟨1, [(1, {1}), (1, {0, 4, 5}), (1, {2, 3, 6})], #[0, 0, 0, 0, 0, 0, 0]⟩,
    .width ⟨1, [(1, {0}), (1, {1}), (1, {2}), (1, {3}), (1, {5}), (1, {4, 6})], #[0, 0, 0, 0, 0, 0, 0]⟩,
    .width ⟨1, [(1, {0}), (1, {1, 5, 6}), (1, {2, 3, 4})], #[0, 0, 0, 0, 0, 0, 0]⟩,
    .independent {0, 1, 2, 3, 4},
    .width ⟨3, [(1, {0, 1, 2}), (1, {0, 1, 3}), (1, {0, 2, 3}), (1, {1, 2, 3}), (3, {4, 5, 6})], #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem four_five_width_obstructions_22_7_96_checked : ∀ i : Fin 11,
    let neighbors := atlasLevel7Rows[96 + i.val]?.getD #[]
    fourFiveWidthObstructionCheck 14 7 (fourFiveRootWidthBudget 7 41 81 neighbors)
      neighbors (widthObstructions22_7_96[i.val]?.getD (.independent ∅)) = true := by
  decide +kernel

end Erdos151.Order67
