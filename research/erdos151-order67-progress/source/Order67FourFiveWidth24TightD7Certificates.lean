import Order67FourFiveWidth24TightD7Block0
import Order67FourFiveWidth24TightD7Block16
import Order67FourFiveWidth24TightD7Block32
import Order67FourFiveWidth24TightD7Block48
import Order67FourFiveWidth24TightD7Block64
import Order67FourFiveWidth24TightD7Block80
import Order67FourFiveWidth24TightD7Block96

namespace Erdos151.Order67

theorem four_five_width24_obstruction_degree7 (i : Fin 107) :
    let neighbors := atlasLevel7Rows[i.val]?.getD #[]
    (False) ∨ ∃ o, fourFiveWidthObstructionCheck 16 7 (fourFiveRootWidthBudget 7 60 102 neighbors) neighbors o = true := by
  by_cases h16 : i.val < 16
  · have hUpper := h16
    let j : Fin 16 := ⟨i.val - 0, by omega⟩
    have hj : 0 + j.val = i.val := by dsimp [j]; omega
    have hCheck := four_five_width24_checked_7_0 j
    refine Or.inr ⟨width24Obstructions_7_0[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using hCheck
  by_cases h32 : i.val < 32
  · have hUpper := h32
    have hLower : 16 ≤ i.val := by omega
    let j : Fin 16 := ⟨i.val - 16, by omega⟩
    have hj : 16 + j.val = i.val := by dsimp [j]; omega
    have hCheck := four_five_width24_checked_7_16 j
    refine Or.inr ⟨width24Obstructions_7_16[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using hCheck
  by_cases h48 : i.val < 48
  · have hUpper := h48
    have hLower : 32 ≤ i.val := by omega
    let j : Fin 16 := ⟨i.val - 32, by omega⟩
    have hj : 32 + j.val = i.val := by dsimp [j]; omega
    have hCheck := four_five_width24_checked_7_32 j
    refine Or.inr ⟨width24Obstructions_7_32[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using hCheck
  by_cases h64 : i.val < 64
  · have hUpper := h64
    have hLower : 48 ≤ i.val := by omega
    let j : Fin 16 := ⟨i.val - 48, by omega⟩
    have hj : 48 + j.val = i.val := by dsimp [j]; omega
    have hCheck := four_five_width24_checked_7_48 j
    refine Or.inr ⟨width24Obstructions_7_48[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using hCheck
  by_cases h80 : i.val < 80
  · have hUpper := h80
    have hLower : 64 ≤ i.val := by omega
    let j : Fin 16 := ⟨i.val - 64, by omega⟩
    have hj : 64 + j.val = i.val := by dsimp [j]; omega
    have hCheck := four_five_width24_checked_7_64 j
    refine Or.inr ⟨width24Obstructions_7_64[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using hCheck
  by_cases h96 : i.val < 96
  · have hUpper := h96
    have hLower : 80 ≤ i.val := by omega
    let j : Fin 16 := ⟨i.val - 80, by omega⟩
    have hj : 80 + j.val = i.val := by dsimp [j]; omega
    have hCheck := four_five_width24_checked_7_80 j
    refine Or.inr ⟨width24Obstructions_7_80[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using hCheck
  · have hUpper := i.isLt
    have hLower : 96 ≤ i.val := by omega
    let j : Fin 11 := ⟨i.val - 96, by omega⟩
    have hj : 96 + j.val = i.val := by dsimp [j]; omega
    have hCheck := four_five_width24_checked_7_96 j
    refine Or.inr ⟨width24Obstructions_7_96[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using hCheck

end Erdos151.Order67
