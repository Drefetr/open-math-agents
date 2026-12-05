import Order67FourFiveWidth21D6Block0
import Order67FourFiveWidthCheck

namespace Erdos151.Order67

theorem d6_width_checks_72_block0 : ∀ i : Fin 16, i.val ≠ 9 →
    let neighbors := atlasLevel6Rows[i.val]?.getD #[]
    fourFiveWidthObstructionCheck 14 6
      (fourFiveRootWidthBudget 6 41 72 neighbors) neighbors
      (widthObstructions21_6_0[i.val]?.getD (.independent ∅)) = true := by
  decide +kernel

end Erdos151.Order67
