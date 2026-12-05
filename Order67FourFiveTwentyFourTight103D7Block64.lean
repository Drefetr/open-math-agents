import Order67FourFiveWidth24TightD7Block64
namespace Erdos151.Order67
theorem d7_width24_checks_103_64 : ∀ i : Fin 16,
  let n := atlasLevel7Rows[64+i.val]?.getD #[]
  fourFiveWidthObstructionCheck 16 7 (fourFiveRootWidthBudget 7 60 103 n) n
    (width24Obstructions_7_64[i.val]?.getD (.independent ∅)) = true := by decide +kernel
end Erdos151.Order67
