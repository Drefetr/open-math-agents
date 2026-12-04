import Order67FourFiveWidth24TightD6Block0
import Order67FourFiveWidth24TightD6Block16
import Order67FourFiveWidth24TightD6Block32

namespace Erdos151.Order67

theorem four_five_width24_obstruction_degree6 (i : Fin 38) :
    let neighbors := atlasLevel6Rows[i.val]?.getD #[]
    (False) ∨ ∃ o, fourFiveWidthObstructionCheck 17 6 (fourFiveRootWidthBudget 6 68 102 neighbors) neighbors o = true := by
  by_cases h16 : i.val < 16
  · have hUpper := h16
    let j : Fin 16 := ⟨i.val - 0, by omega⟩
    have hj : 0 + j.val = i.val := by dsimp [j]; omega
    have hCheck := four_five_width24_checked_6_0 j
    refine Or.inr ⟨width24Obstructions_6_0[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using hCheck
  by_cases h32 : i.val < 32
  · have hUpper := h32
    have hLower : 16 ≤ i.val := by omega
    let j : Fin 16 := ⟨i.val - 16, by omega⟩
    have hj : 16 + j.val = i.val := by dsimp [j]; omega
    have hCheck := four_five_width24_checked_6_16 j
    refine Or.inr ⟨width24Obstructions_6_16[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using hCheck
  · have hUpper := i.isLt
    have hLower : 32 ≤ i.val := by omega
    let j : Fin 6 := ⟨i.val - 32, by omega⟩
    have hj : 32 + j.val = i.val := by dsimp [j]; omega
    have hCheck := four_five_width24_checked_6_32 j
    refine Or.inr ⟨width24Obstructions_6_32[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using hCheck

end Erdos151.Order67
