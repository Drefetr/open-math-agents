import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.Fin

/-! Ten roots choosing among four supports give a three-root fiber. -/
namespace Erdos151.Order67.AfterIsolation
open Finset
open scoped Classical

theorem ten_roots_four_supports_three_fiber {α β : Type*}
    [DecidableEq α] [DecidableEq β]
    (roots : Finset α) (supports : Finset β) (f : α → β)
    (hRoots : roots.card = 10) (hSupports : supports.card ≤ 4)
    (hMaps : ∀ x ∈ roots, f x ∈ supports) :
    ∃ S ∈ supports, 3 ≤ (roots.filter fun x => f x = S).card := by
  have hSize : supports.card * 2 < roots.card := by omega
  obtain ⟨S,hS,hCard⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hMaps hSize
  exact ⟨S,hS,by omega⟩

#print axioms ten_roots_four_supports_three_fiber
end Erdos151.Order67.AfterIsolation
