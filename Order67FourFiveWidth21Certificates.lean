import Order67FourFiveWidth21D3Block0
import Order67FourFiveWidth21D4Block0
import Order67FourFiveWidth21D5Block0
import Order67FourFiveWidth21D6Block0
import Order67FourFiveWidth21D6Block16
import Order67FourFiveWidth21D6Block32

/-! All triangle-free atlas links at the possible root degrees. -/
namespace Erdos151.Order67

theorem four_five_width_obstruction_21_degree3 (i : Fin 3) :
    let neighbors := atlasLevel3Rows[i.val]?.getD #[]
    ∃ obstruction, fourFiveWidthObstructionCheck 17 3
      (fourFiveRootWidthBudget 3 68 71 neighbors) neighbors obstruction = true := by
  have hUpper := i.isLt
  let j : Fin 3 := ⟨i.val - 0, by omega⟩
  have hj : 0 + j.val = i.val := by dsimp [j]; omega
  refine ⟨widthObstructions21_3_0[j.val]?.getD (.independent ∅), ?_⟩
  simpa only [hj] using four_five_width_obstructions_21_3_0_checked j

theorem four_five_width_obstruction_21_degree4 (i : Fin 7) :
    let neighbors := atlasLevel4Rows[i.val]?.getD #[]
    ∃ obstruction, fourFiveWidthObstructionCheck 16 4
      (fourFiveRootWidthBudget 4 56 71 neighbors) neighbors obstruction = true := by
  have hUpper := i.isLt
  let j : Fin 7 := ⟨i.val - 0, by omega⟩
  have hj : 0 + j.val = i.val := by dsimp [j]; omega
  refine ⟨widthObstructions21_4_0[j.val]?.getD (.independent ∅), ?_⟩
  simpa only [hj] using four_five_width_obstructions_21_4_0_checked j

theorem four_five_width_obstruction_21_degree5 (i : Fin 14) :
    let neighbors := atlasLevel5Rows[i.val]?.getD #[]
    ∃ obstruction, fourFiveWidthObstructionCheck 15 5
      (fourFiveRootWidthBudget 5 48 71 neighbors) neighbors obstruction = true := by
  have hUpper := i.isLt
  let j : Fin 14 := ⟨i.val - 0, by omega⟩
  have hj : 0 + j.val = i.val := by dsimp [j]; omega
  refine ⟨widthObstructions21_5_0[j.val]?.getD (.independent ∅), ?_⟩
  simpa only [hj] using four_five_width_obstructions_21_5_0_checked j

theorem four_five_width_obstruction_21_degree6 (i : Fin 38) :
    let neighbors := atlasLevel6Rows[i.val]?.getD #[]
    ∃ obstruction, fourFiveWidthObstructionCheck 14 6
      (fourFiveRootWidthBudget 6 41 71 neighbors) neighbors obstruction = true := by
  by_cases h0 : i.val < 16
  · have hUpper := h0
    let j : Fin 16 := ⟨i.val - 0, by omega⟩
    have hj : 0 + j.val = i.val := by dsimp [j]; omega
    refine ⟨widthObstructions21_6_0[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using four_five_width_obstructions_21_6_0_checked j
  by_cases h16 : i.val < 32
  · have hUpper := h16
    let j : Fin 16 := ⟨i.val - 16, by omega⟩
    have hj : 16 + j.val = i.val := by dsimp [j]; omega
    refine ⟨widthObstructions21_6_16[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using four_five_width_obstructions_21_6_16_checked j
  have hUpper := i.isLt
  let j : Fin 6 := ⟨i.val - 32, by omega⟩
  have hj : 32 + j.val = i.val := by dsimp [j]; omega
  refine ⟨widthObstructions21_6_32[j.val]?.getD (.independent ∅), ?_⟩
  simpa only [hj] using four_five_width_obstructions_21_6_32_checked j

end Erdos151.Order67
