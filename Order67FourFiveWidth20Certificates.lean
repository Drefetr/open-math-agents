import Order67FourFiveWidth20D3Block0
import Order67FourFiveWidth20D4Block0
import Order67FourFiveWidth20D5Block0
import Order67FourFiveWidth20D6Block0
import Order67FourFiveWidth20D6Block16
import Order67FourFiveWidth20D6Block32

/-! All triangle-free atlas links at the possible root degrees. -/
namespace Erdos151.Order67

theorem four_five_width_obstruction_20_degree3 (i : Fin 3) :
    let neighbors := atlasLevel3Rows[i.val]?.getD #[]
    ∃ obstruction, fourFiveWidthObstructionCheck 16 3
      (fourFiveRootWidthBudget 3 56 62 neighbors) neighbors obstruction = true := by
  have hUpper := i.isLt
  let j : Fin 3 := ⟨i.val - 0, by omega⟩
  have hj : 0 + j.val = i.val := by dsimp [j]; omega
  refine ⟨widthObstructions20_3_0[j.val]?.getD (.independent ∅), ?_⟩
  simpa only [hj] using four_five_width_obstructions_20_3_0_checked j

theorem four_five_width_obstruction_20_degree4 (i : Fin 7) :
    let neighbors := atlasLevel4Rows[i.val]?.getD #[]
    ∃ obstruction, fourFiveWidthObstructionCheck 15 4
      (fourFiveRootWidthBudget 4 48 62 neighbors) neighbors obstruction = true := by
  have hUpper := i.isLt
  let j : Fin 7 := ⟨i.val - 0, by omega⟩
  have hj : 0 + j.val = i.val := by dsimp [j]; omega
  refine ⟨widthObstructions20_4_0[j.val]?.getD (.independent ∅), ?_⟩
  simpa only [hj] using four_five_width_obstructions_20_4_0_checked j

theorem four_five_width_obstruction_20_degree5 (i : Fin 14) :
    let neighbors := atlasLevel5Rows[i.val]?.getD #[]
    ∃ obstruction, fourFiveWidthObstructionCheck 14 5
      (fourFiveRootWidthBudget 5 39 62 neighbors) neighbors obstruction = true := by
  have hUpper := i.isLt
  let j : Fin 14 := ⟨i.val - 0, by omega⟩
  have hj : 0 + j.val = i.val := by dsimp [j]; omega
  refine ⟨widthObstructions20_5_0[j.val]?.getD (.independent ∅), ?_⟩
  simpa only [hj] using four_five_width_obstructions_20_5_0_checked j

theorem four_five_width_obstruction_20_degree6 (i : Fin 38) :
    let neighbors := atlasLevel6Rows[i.val]?.getD #[]
    ∃ obstruction, fourFiveWidthObstructionCheck 13 6
      (fourFiveRootWidthBudget 6 33 62 neighbors) neighbors obstruction = true := by
  by_cases h0 : i.val < 16
  · have hUpper := h0
    let j : Fin 16 := ⟨i.val - 0, by omega⟩
    have hj : 0 + j.val = i.val := by dsimp [j]; omega
    refine ⟨widthObstructions20_6_0[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using four_five_width_obstructions_20_6_0_checked j
  by_cases h16 : i.val < 32
  · have hUpper := h16
    let j : Fin 16 := ⟨i.val - 16, by omega⟩
    have hj : 16 + j.val = i.val := by dsimp [j]; omega
    refine ⟨widthObstructions20_6_16[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using four_five_width_obstructions_20_6_16_checked j
  have hUpper := i.isLt
  let j : Fin 6 := ⟨i.val - 32, by omega⟩
  have hj : 32 + j.val = i.val := by dsimp [j]; omega
  refine ⟨widthObstructions20_6_32[j.val]?.getD (.independent ∅), ?_⟩
  simpa only [hj] using four_five_width_obstructions_20_6_32_checked j

end Erdos151.Order67
