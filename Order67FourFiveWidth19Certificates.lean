import Order67FourFiveWidth19D3Block0
import Order67FourFiveWidth19D4Block0
import Order67FourFiveWidth19D5Block0

/-! All triangle-free atlas links at the possible root degrees. -/
namespace Erdos151.Order67

theorem four_five_width_obstruction_19_degree3 (i : Fin 3) :
    let neighbors := atlasLevel3Rows[i.val]?.getD #[]
    ∃ obstruction, fourFiveWidthObstructionCheck 15 3
      (fourFiveRootWidthBudget 3 48 55 neighbors) neighbors obstruction = true := by
  have hUpper := i.isLt
  let j : Fin 3 := ⟨i.val - 0, by omega⟩
  have hj : 0 + j.val = i.val := by dsimp [j]; omega
  refine ⟨widthObstructions19_3_0[j.val]?.getD (.independent ∅), ?_⟩
  simpa only [hj] using four_five_width_obstructions_19_3_0_checked j

theorem four_five_width_obstruction_19_degree4 (i : Fin 7) :
    let neighbors := atlasLevel4Rows[i.val]?.getD #[]
    ∃ obstruction, fourFiveWidthObstructionCheck 14 4
      (fourFiveRootWidthBudget 4 39 55 neighbors) neighbors obstruction = true := by
  have hUpper := i.isLt
  let j : Fin 7 := ⟨i.val - 0, by omega⟩
  have hj : 0 + j.val = i.val := by dsimp [j]; omega
  refine ⟨widthObstructions19_4_0[j.val]?.getD (.independent ∅), ?_⟩
  simpa only [hj] using four_five_width_obstructions_19_4_0_checked j

theorem four_five_width_obstruction_19_degree5 (i : Fin 14) :
    let neighbors := atlasLevel5Rows[i.val]?.getD #[]
    ∃ obstruction, fourFiveWidthObstructionCheck 13 5
      (fourFiveRootWidthBudget 5 33 55 neighbors) neighbors obstruction = true := by
  have hUpper := i.isLt
  let j : Fin 14 := ⟨i.val - 0, by omega⟩
  have hj : 0 + j.val = i.val := by dsimp [j]; omega
  refine ⟨widthObstructions19_5_0[j.val]?.getD (.independent ∅), ?_⟩
  simpa only [hj] using four_five_width_obstructions_19_5_0_checked j

end Erdos151.Order67
