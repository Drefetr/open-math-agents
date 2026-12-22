import Order67FourFiveWidthCheck
import Order67TriangleFreeAtlasEightLevel8

/-! Six checked width obstructions for the dense eight-neighbor links. -/
namespace Erdos151.Order67

open Finset SimpleGraph

private def twentyFourDenseLinkObstruction (i : Fin 410) : FourFiveWidthObstruction 8 :=
  match i.val with
  | 249 => .width ⟨1, [(1, {0}), (1, {1, 3, 4}), (1, {2}), (1, {5, 6, 7})], #[]⟩
  | 250 => .width ⟨1, [(1, {0}), (1, {1}), (1, {2, 3, 4}), (1, {5, 6, 7})], #[]⟩
  | 251 => .width ⟨1, [(1, {0, 6, 7}), (1, {1, 3, 4}), (1, {2}), (1, {5})], #[]⟩
  | 306 => .width ⟨1, [(1, {0, 6, 7}), (1, {1, 4, 5}), (1, {2}), (1, {3})], #[]⟩
  | _ => .independent {0, 1, 2, 3, 4}

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem twenty_four_dense_link_obstructions_checked : ∀ i : Fin 410,
    let near := atlasLevel8Rows[i.val]?.getD #[]
    14 ≤ (atlasGraphOfRows (n := 8) near).edgeFinset.card →
    fourFiveWidthObstructionCheck 15 8 (fourFiveRootWidthBudget 8 50 103 near) near
      (twentyFourDenseLinkObstruction i) = true := by
  decide +kernel

theorem twenty_four_dense_link_obstruction (i : Fin 410) :
    let near := atlasLevel8Rows[i.val]?.getD #[]
    14 ≤ (atlasGraphOfRows (n := 8) near).edgeFinset.card →
    ∃ obstruction, fourFiveWidthObstructionCheck 15 8 (fourFiveRootWidthBudget 8 50 103 near) near obstruction = true := by
  dsimp only
  intro hDense
  exact ⟨twentyFourDenseLinkObstruction i, twenty_four_dense_link_obstructions_checked i hDense⟩

end Erdos151.Order67
