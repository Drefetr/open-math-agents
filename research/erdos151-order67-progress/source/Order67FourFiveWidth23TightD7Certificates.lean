import Order67FourFiveWidth23TightD7Block0
import Order67FourFiveWidth23TightD7Block16
import Order67FourFiveWidth23TightD7Block32
import Order67FourFiveWidth23TightD7Block48
import Order67FourFiveWidth23TightD7Block64
import Order67FourFiveWidth23TightD7Block80
import Order67FourFiveWidth23TightD7Block96

/- The only rows not individually excluded by the checked width table. -/
namespace Erdos151.Order67

theorem four_five_width_obstruction_23_tight_degree7 (i : Fin 107) :
    let neighbors := atlasLevel7Rows[i.val]?.getD #[]
    (i.val = 46 ∨ i.val = 55 ∨ i.val = 82) ∨ ∃ obstruction, fourFiveWidthObstructionCheck 15 7 (fourFiveRootWidthBudget 7 50 92 neighbors) neighbors obstruction = true := by
  by_cases h46 : i.val = 46
  · exact Or.inl (by simp [h46])
  by_cases h55 : i.val = 55
  · exact Or.inl (by simp [h55])
  by_cases h82 : i.val = 82
  · exact Or.inl (by simp [h82])
  by_cases h16 : i.val < 16
  · have hUpper := h16
    let j : Fin 16 := ⟨i.val - 0, by omega⟩
    have hj : 0 + j.val = i.val := by dsimp [j]; omega
    have hCheck := four_five_width_obstructions_23_tight_7_0_checked j
    refine Or.inr ⟨widthObstructions23Tight_7_0[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using hCheck
  by_cases h32 : i.val < 32
  · have hUpper := h32
    have hLower : 16 ≤ i.val := by omega
    let j : Fin 16 := ⟨i.val - 16, by omega⟩
    have hj : 16 + j.val = i.val := by dsimp [j]; omega
    have hCheck := four_five_width_obstructions_23_tight_7_16_checked j
    refine Or.inr ⟨widthObstructions23Tight_7_16[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using hCheck
  by_cases h48 : i.val < 48
  · have hUpper := h48
    have hLower : 32 ≤ i.val := by omega
    let j : Fin 16 := ⟨i.val - 32, by omega⟩
    have hj : 32 + j.val = i.val := by dsimp [j]; omega
    have hGood46 : j.val ≠ 14 := by
      intro heq; apply h46; rw [← hj]; omega
    have hCheck := four_five_width_obstructions_23_tight_7_32_checked j hGood46
    refine Or.inr ⟨widthObstructions23Tight_7_32[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using hCheck
  by_cases h64 : i.val < 64
  · have hUpper := h64
    have hLower : 48 ≤ i.val := by omega
    let j : Fin 16 := ⟨i.val - 48, by omega⟩
    have hj : 48 + j.val = i.val := by dsimp [j]; omega
    have hGood55 : j.val ≠ 7 := by
      intro heq; apply h55; rw [← hj]; omega
    have hCheck := four_five_width_obstructions_23_tight_7_48_checked j hGood55
    refine Or.inr ⟨widthObstructions23Tight_7_48[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using hCheck
  by_cases h80 : i.val < 80
  · have hUpper := h80
    have hLower : 64 ≤ i.val := by omega
    let j : Fin 16 := ⟨i.val - 64, by omega⟩
    have hj : 64 + j.val = i.val := by dsimp [j]; omega
    have hCheck := four_five_width_obstructions_23_tight_7_64_checked j
    refine Or.inr ⟨widthObstructions23Tight_7_64[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using hCheck
  by_cases h96 : i.val < 96
  · have hUpper := h96
    have hLower : 80 ≤ i.val := by omega
    let j : Fin 16 := ⟨i.val - 80, by omega⟩
    have hj : 80 + j.val = i.val := by dsimp [j]; omega
    have hGood82 : j.val ≠ 2 := by
      intro heq; apply h82; rw [← hj]; omega
    have hCheck := four_five_width_obstructions_23_tight_7_80_checked j hGood82
    refine Or.inr ⟨widthObstructions23Tight_7_80[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using hCheck
  · have hUpper := i.isLt
    have hLower : 96 ≤ i.val := by omega
    let j : Fin 11 := ⟨i.val - 96, by omega⟩
    have hj : 96 + j.val = i.val := by dsimp [j]; omega
    have hCheck := four_five_width_obstructions_23_tight_7_96_checked j
    refine Or.inr ⟨widthObstructions23Tight_7_96[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using hCheck

end Erdos151.Order67
