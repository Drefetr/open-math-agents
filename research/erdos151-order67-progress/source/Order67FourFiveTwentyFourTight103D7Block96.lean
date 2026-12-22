import Order67FourFiveWidth24TightD7Block96
namespace Erdos151.Order67
theorem d7_width24_checks_103_96 : ∀ i : Fin 11,
  let n := atlasLevel7Rows[96+i.val]?.getD #[]
  fourFiveWidthObstructionCheck 16 7 (fourFiveRootWidthBudget 7 60 103 n) n
    (width24Obstructions_7_96[i.val]?.getD (.independent ∅)) = true := by decide +kernel
end Erdos151.Order67
