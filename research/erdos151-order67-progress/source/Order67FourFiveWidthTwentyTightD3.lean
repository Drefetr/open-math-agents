import Order67FourFiveWidthCheck
import Order67TriangleFreeAtlasEightLevel3

/-! Width inequalities for a sparse twenty-vertex root. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 10000

private abbrev twentyTightDegree3Obstructions : Array (FourFiveWidthObstruction 3) := #[
  .width ⟨1, [(1, {0, 1, 2})], #[0, 0, 0]⟩,
  .width ⟨1, [(1, {2}), (1, {0, 1})], #[0, 0, 0]⟩,
  .width ⟨1, [(1, {2}), (1, {0, 1})], #[0, 0, 0]⟩]

private theorem twenty_tight_degree_3_checks : ∀ i : Fin 3,
    fourFiveWidthObstructionCheck 16 3 (fourFiveRootWidthBudget 3 56 66 (atlasLevel3Rows[i.val]?.getD #[])) (atlasLevel3Rows[i.val]?.getD #[])
      (twentyTightDegree3Obstructions[i.val]?.getD (.independent ∅)) = true := by
  decide +kernel

theorem four_five_twenty_tight_width_3 (i : Fin 3) :
    ∃ obstruction, fourFiveWidthObstructionCheck 16 3 (fourFiveRootWidthBudget 3 56 66 (atlasLevel3Rows[i.val]?.getD #[])) (atlasLevel3Rows[i.val]?.getD #[]) obstruction = true :=
  ⟨_, twenty_tight_degree_3_checks i⟩

end Erdos151.Order67
