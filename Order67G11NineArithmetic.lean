import Std

namespace Erdos151.Order67.G11.Nine

/-- Arithmetic transfer for the small core with at most nine heavy vertices.
The comparison bound is split at 315 edges.  The 60-unit drop is only
needed at shortfall eight; at larger shortfalls the old fee is retained. -/
theorem shiftedSquare
    (e flow weight debt bareLoss fee delta excess dense : Nat)
    (eMin : 312 ≤ e)
    (width : 3 * (36 + 4 * e) + delta ≤ flow + 12 * bareLoss)
    (weightCap : weight ≤ 261)
    (comparison : e ≤ 315 → weight ≤ 67 + 57 + 32 * (e - 312) + fee + 2 * delta)
    (mass₁ : 8 ≤ excess)
    (mass₂ : 18 ≤ excess + 2 * dense)
    (loss : 13 * bareLoss + 8 ≤ debt)
    (feeCap : fee + (if debt = 8 then 14 else 16) ≤ 19 + 2 * debt) :
    (if debt = 8 then 306330 else 306390) + 30 * weight ≤
      80 * flow + 120 * excess + 96 * dense + 135 * debt := by
  by_cases low : e ≤ 315
  · have edge := comparison low
    by_cases bad : debt = 8 <;> simp [bad] at feeCap ⊢ <;> omega
  · by_cases bad : debt = 8 <;> simp [bad] at feeCap ⊢ <;> omega

#print axioms shiftedSquare
end Erdos151.Order67.G11.Nine
