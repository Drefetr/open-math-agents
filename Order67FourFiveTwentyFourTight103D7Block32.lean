import Order67FourFiveWidth24TightD7Block32
namespace Erdos151.Order67
theorem d7_width24_checks_103_32 : ∀ i : Fin 16, i.val ≠ 8 →
  let n := atlasLevel7Rows[32+i.val]?.getD #[]
  fourFiveWidthObstructionCheck 16 7 (fourFiveRootWidthBudget 7 60 103 n) n
    (width24Obstructions_7_32[i.val]?.getD (.independent ∅)) = true := by decide +kernel
end Erdos151.Order67
