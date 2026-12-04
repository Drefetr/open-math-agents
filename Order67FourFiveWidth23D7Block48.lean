import Order67FourFiveWidthCheck
import Order67TriangleFreeAtlasEightLevel7

/-! Checked width inequalities for a block of triangle-free atlas graphs. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 10000

abbrev widthObstructions23_7_48 : Array (FourFiveWidthObstruction 7) := #[.width ⟨1, [(1, {0}), (1, {1}), (1, {2}), (1, {3}), (1, {4}), (1, {5, 6})], #[0, 0, 0, 0, 0, 0, 0]⟩,
    .width ⟨1, [(1, {0}), (1, {1}), (1, {2}), (1, {3}), (1, {4}), (1, {5}), (1, {6})], #[0, 0, 0, 0, 0, 0, 0]⟩,
    .width ⟨1, [(1, {0}), (1, {1}), (1, {2}), (1, {3}), (1, {4}), (1, {5}), (1, {6})], #[0, 0, 0, 0, 0, 0, 0]⟩,
    .width ⟨1, [(1, {0}), (1, {1, 5, 6}), (1, {2, 3, 4})], #[0, 0, 0, 0, 0, 0, 0]⟩,
    .width ⟨1, [(1, {0}), (1, {1}), (1, {3}), (1, {6}), (1, {2, 4, 5})], #[0, 0, 0, 0, 0, 0, 0]⟩,
    .width ⟨1, [(1, {0}), (1, {1}), (1, {2}), (1, {3}), (1, {4}), (1, {5, 6})], #[0, 0, 0, 0, 0, 0, 0]⟩,
    .width ⟨1, [(1, {0}), (1, {1}), (1, {2}), (1, {4}), (1, {5}), (1, {3, 6})], #[0, 0, 0, 0, 0, 0, 0]⟩,
    .width ⟨1, [(1, {0}), (1, {1}), (1, {2}), (1, {3}), (1, {4}), (1, {5}), (1, {6})], #[0, 0, 0, 0, 0, 0, 0]⟩,
    .width ⟨1, [(1, {0}), (1, {1, 5, 6}), (1, {2, 3, 4})], #[0, 0, 0, 0, 0, 0, 0]⟩,
    .width ⟨1, [(1, {0}), (1, {1, 3, 6}), (1, {2, 4, 5})], #[0, 0, 0, 0, 0, 0, 0]⟩,
    .width ⟨1, [(1, {1}), (1, {2}), (1, {3}), (1, {4}), (1, {0, 5, 6})], #[0, 0, 0, 0, 0, 0, 0]⟩,
    .width ⟨1, [(1, {0}), (1, {1}), (1, {2}), (1, {3}), (1, {4}), (1, {5}), (1, {6})], #[0, 0, 0, 0, 0, 0, 0]⟩,
    .width ⟨1, [(1, {0}), (1, {1}), (1, {2}), (1, {3}), (1, {4}), (1, {5}), (1, {6})], #[0, 0, 0, 0, 0, 0, 0]⟩,
    .width ⟨1, [(1, {0}), (1, {1}), (1, {5, 6}), (1, {2, 3, 4})], #[0, 0, 0, 0, 0, 0, 0]⟩,
    .width ⟨1, [(1, {0}), (1, {1}), (1, {2}), (1, {3}), (1, {4}), (1, {5}), (1, {6})], #[0, 0, 0, 0, 0, 0, 0]⟩,
    .width ⟨1, [(1, {1}), (1, {0, 5, 6}), (1, {2, 3, 4})], #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem four_five_width_obstructions_23_7_48_checked : ∀ i : Fin 16,
    let neighbors := atlasLevel7Rows[48 + i.val]?.getD #[]
    fourFiveWidthObstructionCheck 15 7 (fourFiveRootWidthBudget 7 48 89 neighbors)
      neighbors (widthObstructions23_7_48[i.val]?.getD (.independent ∅)) = true := by
  decide +kernel

end Erdos151.Order67
