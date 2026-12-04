import Order67FourFiveWidth22D4Block0
import Order67FourFiveWidth22D5Block0
import Order67FourFiveWidth22D6Block0
import Order67FourFiveWidth22D6Block16
import Order67FourFiveWidth22D6Block32
import Order67FourFiveWidth22D7Block0
import Order67FourFiveWidth22D7Block16
import Order67FourFiveWidth22D7Block32
import Order67FourFiveWidth22D7Block48
import Order67FourFiveWidth22D7Block64
import Order67FourFiveWidth22D7Block80
import Order67FourFiveWidth22D7Block96

/-! All triangle-free atlas links at the possible root degrees. -/
namespace Erdos151.Order67

theorem four_five_width_obstruction_22_degree4 (i : Fin 7) :
    let neighbors := atlasLevel4Rows[i.val]?.getD #[]
    ∃ obstruction, fourFiveWidthObstructionCheck 17 4
      (fourFiveRootWidthBudget 4 68 81 neighbors) neighbors obstruction = true := by
  have hUpper := i.isLt
  let j : Fin 7 := ⟨i.val - 0, by omega⟩
  have hj : 0 + j.val = i.val := by dsimp [j]; omega
  refine ⟨widthObstructions22_4_0[j.val]?.getD (.independent ∅), ?_⟩
  simpa only [hj] using four_five_width_obstructions_22_4_0_checked j

theorem four_five_width_obstruction_22_degree5 (i : Fin 14) :
    let neighbors := atlasLevel5Rows[i.val]?.getD #[]
    ∃ obstruction, fourFiveWidthObstructionCheck 16 5
      (fourFiveRootWidthBudget 5 56 81 neighbors) neighbors obstruction = true := by
  have hUpper := i.isLt
  let j : Fin 14 := ⟨i.val - 0, by omega⟩
  have hj : 0 + j.val = i.val := by dsimp [j]; omega
  refine ⟨widthObstructions22_5_0[j.val]?.getD (.independent ∅), ?_⟩
  simpa only [hj] using four_five_width_obstructions_22_5_0_checked j

theorem four_five_width_obstruction_22_degree6 (i : Fin 38) :
    let neighbors := atlasLevel6Rows[i.val]?.getD #[]
    ∃ obstruction, fourFiveWidthObstructionCheck 15 6
      (fourFiveRootWidthBudget 6 49 81 neighbors) neighbors obstruction = true := by
  by_cases h0 : i.val < 16
  · have hUpper := h0
    let j : Fin 16 := ⟨i.val - 0, by omega⟩
    have hj : 0 + j.val = i.val := by dsimp [j]; omega
    refine ⟨widthObstructions22_6_0[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using four_five_width_obstructions_22_6_0_checked j
  by_cases h16 : i.val < 32
  · have hUpper := h16
    let j : Fin 16 := ⟨i.val - 16, by omega⟩
    have hj : 16 + j.val = i.val := by dsimp [j]; omega
    refine ⟨widthObstructions22_6_16[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using four_five_width_obstructions_22_6_16_checked j
  have hUpper := i.isLt
  let j : Fin 6 := ⟨i.val - 32, by omega⟩
  have hj : 32 + j.val = i.val := by dsimp [j]; omega
  refine ⟨widthObstructions22_6_32[j.val]?.getD (.independent ∅), ?_⟩
  simpa only [hj] using four_five_width_obstructions_22_6_32_checked j

theorem four_five_width_obstruction_22_degree7 (i : Fin 107) :
    let neighbors := atlasLevel7Rows[i.val]?.getD #[]
    ∃ obstruction, fourFiveWidthObstructionCheck 14 7
      (fourFiveRootWidthBudget 7 41 81 neighbors) neighbors obstruction = true := by
  by_cases h0 : i.val < 16
  · have hUpper := h0
    let j : Fin 16 := ⟨i.val - 0, by omega⟩
    have hj : 0 + j.val = i.val := by dsimp [j]; omega
    refine ⟨widthObstructions22_7_0[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using four_five_width_obstructions_22_7_0_checked j
  by_cases h16 : i.val < 32
  · have hUpper := h16
    let j : Fin 16 := ⟨i.val - 16, by omega⟩
    have hj : 16 + j.val = i.val := by dsimp [j]; omega
    refine ⟨widthObstructions22_7_16[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using four_five_width_obstructions_22_7_16_checked j
  by_cases h32 : i.val < 48
  · have hUpper := h32
    let j : Fin 16 := ⟨i.val - 32, by omega⟩
    have hj : 32 + j.val = i.val := by dsimp [j]; omega
    refine ⟨widthObstructions22_7_32[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using four_five_width_obstructions_22_7_32_checked j
  by_cases h48 : i.val < 64
  · have hUpper := h48
    let j : Fin 16 := ⟨i.val - 48, by omega⟩
    have hj : 48 + j.val = i.val := by dsimp [j]; omega
    refine ⟨widthObstructions22_7_48[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using four_five_width_obstructions_22_7_48_checked j
  by_cases h64 : i.val < 80
  · have hUpper := h64
    let j : Fin 16 := ⟨i.val - 64, by omega⟩
    have hj : 64 + j.val = i.val := by dsimp [j]; omega
    refine ⟨widthObstructions22_7_64[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using four_five_width_obstructions_22_7_64_checked j
  by_cases h80 : i.val < 96
  · have hUpper := h80
    let j : Fin 16 := ⟨i.val - 80, by omega⟩
    have hj : 80 + j.val = i.val := by dsimp [j]; omega
    refine ⟨widthObstructions22_7_80[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using four_five_width_obstructions_22_7_80_checked j
  have hUpper := i.isLt
  let j : Fin 11 := ⟨i.val - 96, by omega⟩
  have hj : 96 + j.val = i.val := by dsimp [j]; omega
  refine ⟨widthObstructions22_7_96[j.val]?.getD (.independent ∅), ?_⟩
  simpa only [hj] using four_five_width_obstructions_22_7_96_checked j

end Erdos151.Order67
