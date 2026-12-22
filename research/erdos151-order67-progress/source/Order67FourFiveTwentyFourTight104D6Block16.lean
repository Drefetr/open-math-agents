import Order67FourFiveWidth24TightD6Block16
namespace Erdos151.Order67
theorem d6_width24_checks_104_16 : ∀ i : Fin 16,
  let n := atlasLevel6Rows[16+i.val]?.getD #[]
  fourFiveWidthObstructionCheck 17 6 (fourFiveRootWidthBudget 6 68 104 n) n
    (width24Obstructions_6_16[i.val]?.getD (.independent ∅)) = true := by decide +kernel
end Erdos151.Order67
