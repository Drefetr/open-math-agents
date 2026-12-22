import Order67FourFiveWidth24TightD6Block0
namespace Erdos151.Order67
theorem d6_width24_checks_104_0 : ∀ i : Fin 16, i.val ≠ 3 →
  let n := atlasLevel6Rows[i.val]?.getD #[]
  fourFiveWidthObstructionCheck 17 6 (fourFiveRootWidthBudget 6 68 104 n) n
    (width24Obstructions_6_0[i.val]?.getD (.independent ∅)) = true := by decide +kernel
end Erdos151.Order67
