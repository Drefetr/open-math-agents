import Order67ThirteenHighTwelveNoEightNineATwoPDeficientDOrRProfile

/-! The bare graph on four marked highs has at most four edges. -/
namespace Erdos151.Order67
open Finset SimpleGraph

open Classical in
theorem bare_triangle_indicator_sum_le_two
    {G : SimpleGraph (Fin 67)} (x y z : Fin 67) :
    (if Bare G x y then 1 else 0) + (if Bare G x z then 1 else 0) +
      (if Bare G y z then 1 else 0) ≤ 2 := by
  by_cases hxy : Bare G x y <;> by_cases hxz : Bare G x z <;> by_cases hyz : Bare G y z
  all_goals simp only [hxy, hxz, hyz, if_true, if_false]
  all_goals first | omega | exact False.elim (hxy.2 ⟨z, hxz.1.symm, hyz.1.symm⟩)

open Classical in
theorem four_high_bare_edge_indicator_cap
    {G : SimpleGraph (Fin 67)} (p r q s : Fin 67) :
    (if Bare G p r then 1 else 0) + (if Bare G p q then 1 else 0) +
      (if Bare G p s then 1 else 0) + (if Bare G r q then 1 else 0) +
      (if Bare G r s then 1 else 0) + (if Bare G q s then 1 else 0) ≤ 4 := by
  have h1 := bare_triangle_indicator_sum_le_two (G := G) p r q
  have h2 := bare_triangle_indicator_sum_le_two (G := G) p r s
  have h3 := bare_triangle_indicator_sum_le_two (G := G) p q s
  have h4 := bare_triangle_indicator_sum_le_two (G := G) r q s
  omega

#print axioms four_high_bare_edge_indicator_cap
end Erdos151.Order67
