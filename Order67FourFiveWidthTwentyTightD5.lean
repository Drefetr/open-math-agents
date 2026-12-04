import Order67FourFiveWidthCheck
import Order67TriangleFreeAtlasEightLevel5

/-! Width inequalities for a sparse twenty-vertex root. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 10000

private abbrev twentyTightDegree5Obstructions : Array (FourFiveWidthObstruction 5) := #[
  .independent {0, 1, 2, 3, 4},
  .width ⟨1, [(1, {0}), (1, {1}), (1, {2}), (1, {3}), (1, {4})], #[0, 0, 0, 0, 0]⟩,
  .width ⟨2, [(1, {4}), (1, {0, 1, 4}), (1, {0, 2, 3}), (1, {1, 2, 3})], #[0, 0, 0, 0, 0]⟩,
  .width ⟨1, [(1, {1}), (1, {4}), (1, {0, 2, 3})], #[0, 0, 0, 0, 0]⟩,
  .width ⟨1, [(1, {2, 3}), (1, {0, 1, 4})], #[0, 0, 0, 0, 0]⟩,
  .width ⟨1, [(1, {2, 3}), (1, {0, 1, 4})], #[0, 0, 0, 0, 0]⟩,
  .width ⟨1, [(1, {0, 4}), (1, {1, 2, 3})], #[0, 0, 0, 0, 0]⟩,
  .width ⟨1, [(1, {0, 4}), (1, {1, 2, 3})], #[0, 0, 0, 0, 0]⟩,
  .width ⟨1, [(1, {2, 3}), (1, {0, 1, 4})], #[0, 0, 0, 0, 0]⟩,
  .width ⟨2, [(1, {0, 3}), (1, {0, 4}), (1, {1, 2}), (1, {1, 4}), (1, {2, 3})], #[0, 0, 0, 0, 0]⟩,
  .width ⟨1, [(1, {0, 4}), (1, {1, 2, 3})], #[0, 0, 0, 0, 0]⟩,
  .width ⟨1, [(1, {1, 4}), (1, {0, 2, 3})], #[0, 0, 0, 0, 0]⟩,
  .width ⟨3, [(3, {4}), (1, {0, 1, 2}), (1, {0, 1, 3}), (1, {0, 2, 3}), (1, {1, 2, 3})], #[0, 0, 0, 0, 0]⟩,
  .width ⟨1, [(1, {3, 4}), (1, {0, 1, 2})], #[0, 0, 0, 0, 0]⟩]

private theorem twenty_tight_degree_5_checks : ∀ i : Fin 14,
    fourFiveWidthObstructionCheck 14 5 (fourFiveRootWidthBudget 5 41 64 (atlasLevel5Rows[i.val]?.getD #[])) (atlasLevel5Rows[i.val]?.getD #[])
      (twentyTightDegree5Obstructions[i.val]?.getD (.independent ∅)) = true := by
  decide +kernel

theorem four_five_twenty_tight_width_5 (i : Fin 14) :
    ∃ obstruction, fourFiveWidthObstructionCheck 14 5 (fourFiveRootWidthBudget 5 41 64 (atlasLevel5Rows[i.val]?.getD #[])) (atlasLevel5Rows[i.val]?.getD #[]) obstruction = true :=
  ⟨_, twenty_tight_degree_5_checks i⟩

end Erdos151.Order67
