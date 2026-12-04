import Order67FourFiveWidthCheck
import Order67TriangleFreeAtlasEightLevel4

/-! Width inequalities for a sparse twenty-vertex root. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 10000

private abbrev twentyTightDegree4Obstructions : Array (FourFiveWidthObstruction 4) := #[
  .width ⟨3, [(1, {0, 1, 2}), (1, {0, 1, 3}), (1, {0, 2, 3}), (1, {1, 2, 3})], #[0, 0, 0, 0]⟩,
  .width ⟨1, [(1, {3}), (1, {0, 1, 2})], #[0, 0, 0, 0]⟩,
  .width ⟨1, [(1, {0, 3}), (1, {1, 2})], #[0, 0, 0, 0]⟩,
  .width ⟨1, [(1, {0, 2}), (1, {1, 3})], #[0, 0, 0, 0]⟩,
  .width ⟨1, [(1, {0, 3}), (1, {1, 2})], #[0, 0, 0, 0]⟩,
  .width ⟨1, [(1, {0, 3}), (1, {1, 2})], #[0, 0, 0, 0]⟩,
  .width ⟨1, [(1, {3}), (1, {0, 1, 2})], #[0, 0, 0, 0]⟩]

private theorem twenty_tight_degree_4_checks : ∀ i : Fin 7,
    fourFiveWidthObstructionCheck 15 4 (fourFiveRootWidthBudget 4 48 66 (atlasLevel4Rows[i.val]?.getD #[])) (atlasLevel4Rows[i.val]?.getD #[])
      (twentyTightDegree4Obstructions[i.val]?.getD (.independent ∅)) = true := by
  decide +kernel

theorem four_five_twenty_tight_width_4 (i : Fin 7) :
    ∃ obstruction, fourFiveWidthObstructionCheck 15 4 (fourFiveRootWidthBudget 4 48 66 (atlasLevel4Rows[i.val]?.getD #[])) (atlasLevel4Rows[i.val]?.getD #[]) obstruction = true :=
  ⟨_, twenty_tight_degree_4_checks i⟩

end Erdos151.Order67
