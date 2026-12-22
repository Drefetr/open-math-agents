import Order67ThirteenHighTwelveCycleTenHalfCompact

namespace Erdos151.Order67.AfterIsolation
open Finset
open scoped Classical

theorem cycle_ten_independent_five_missing_vertex_unique
    (A B : Finset (Fin 10)) (i : Fin 10)
    (hAc : A.card = 5) (hBc : B.card = 5)
    (hAi : cycle10Independent A) (hBi : cycle10Independent B)
    (hiA : i ∉ A) (hiB : i ∉ B) : A = B := by
  have hA := cycle_ten_independent_five_is_alternating_compact A hAc hAi
  have hB := cycle_ten_independent_five_is_alternating_compact B hBc hBi
  rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
  · rfl
  · simp [cycle10Even,cycle10Odd] at hiA hiB
    omega
  · simp [cycle10Even,cycle10Odd] at hiA hiB
    omega
  · rfl

#print axioms cycle_ten_independent_five_missing_vertex_unique
end Erdos151.Order67.AfterIsolation
