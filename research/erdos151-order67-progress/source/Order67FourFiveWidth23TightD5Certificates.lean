import Order67FourFiveWidth23TightD5Block0

/- The only rows not individually excluded by the checked width table. -/
namespace Erdos151.Order67

theorem four_five_width_obstruction_23_tight_degree5 (i : Fin 14) :
    let neighbors := atlasLevel5Rows[i.val]?.getD #[]
    (False) ∨ ∃ obstruction, fourFiveWidthObstructionCheck 17 5 (fourFiveRootWidthBudget 5 68 92 neighbors) neighbors obstruction = true := by
  · have hUpper := i.isLt
    let j : Fin 14 := ⟨i.val - 0, by omega⟩
    have hj : 0 + j.val = i.val := by dsimp [j]; omega
    have hCheck := four_five_width_obstructions_23_tight_5_0_checked j
    refine Or.inr ⟨widthObstructions23Tight_5_0[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using hCheck

end Erdos151.Order67
