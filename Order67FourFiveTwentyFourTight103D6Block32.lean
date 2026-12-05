import Order67FourFiveWidth24TightD6Block32
namespace Erdos151.Order67
theorem d6_width24_checks_103_32 : ∀ i : Fin 6,
  let n := atlasLevel6Rows[32+i.val]?.getD #[]
  fourFiveWidthObstructionCheck 17 6 (fourFiveRootWidthBudget 6 68 103 n) n
    (width24Obstructions_6_32[i.val]?.getD (.independent ∅)) = true := by decide +kernel
end Erdos151.Order67
