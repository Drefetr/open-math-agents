import Order67ThirteenHighTwelveNoEightFourHighExteriorRows

/-! Equality in the four-high bare edge cap forces degree two at every mark. -/
namespace Erdos151.Order67
open Finset SimpleGraph

open Classical in
theorem four_high_bare_saturated_degrees
    {G : SimpleGraph (Fin 67)} (p r q s : Fin 67)
    (hFour : (if Bare G p r then 1 else 0) + (if Bare G p q then 1 else 0) +
      (if Bare G p s then 1 else 0) + (if Bare G r q then 1 else 0) +
      (if Bare G r s then 1 else 0) + (if Bare G q s then 1 else 0) = 4) :
    (if Bare G p r then 1 else 0) + (if Bare G p q then 1 else 0) + (if Bare G p s then 1 else 0) = 2 ∧
    (if Bare G p r then 1 else 0) + (if Bare G r q then 1 else 0) + (if Bare G r s then 1 else 0) = 2 ∧
    (if Bare G p q then 1 else 0) + (if Bare G r q then 1 else 0) + (if Bare G q s then 1 else 0) = 2 ∧
    (if Bare G p s then 1 else 0) + (if Bare G r s then 1 else 0) + (if Bare G q s then 1 else 0) = 2 := by
  have h1 := bare_triangle_indicator_sum_le_two (G := G) p r q
  have h2 := bare_triangle_indicator_sum_le_two (G := G) p r s
  have h3 := bare_triangle_indicator_sum_le_two (G := G) p q s
  have h4 := bare_triangle_indicator_sum_le_two (G := G) r q s
  omega

#print axioms four_high_bare_saturated_degrees
end Erdos151.Order67
