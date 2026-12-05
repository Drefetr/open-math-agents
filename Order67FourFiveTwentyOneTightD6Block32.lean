import Order67FourFiveWidth21D6Block32
import Order67FourFiveWidthCheck

namespace Erdos151.Order67

theorem d6_width_checks_72_block32 : ∀ i : Fin 6,
    let neighbors := atlasLevel6Rows[32 + i.val]?.getD #[]
    fourFiveWidthObstructionCheck 14 6
      (fourFiveRootWidthBudget 6 41 72 neighbors) neighbors
      (widthObstructions21_6_32[i.val]?.getD (.independent ∅)) = true := by
  decide +kernel

end Erdos151.Order67
