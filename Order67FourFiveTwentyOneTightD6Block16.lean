import Order67FourFiveWidth21D6Block16
import Order67FourFiveWidthCheck

namespace Erdos151.Order67

theorem d6_width_checks_72_block16 : ∀ i : Fin 16,
    let neighbors := atlasLevel6Rows[16 + i.val]?.getD #[]
    fourFiveWidthObstructionCheck 14 6
      (fourFiveRootWidthBudget 6 41 72 neighbors) neighbors
      (widthObstructions21_6_16[i.val]?.getD (.independent ∅)) = true := by
  decide +kernel

end Erdos151.Order67
