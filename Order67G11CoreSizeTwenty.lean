import Order67G11CoreSizeNineBridge
import Order67G11CoreSizeNineData

/-! The exceptional nine-position branch cannot occur at the sparse
remainder of a nineteen-vertex critical core. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph
open scoped Classical
variable {n : Nat} {G Q : SimpleGraph (Fin n)}

theorem Critical.twenty (core : Critical G Q) : 20 ≤ (active Q).card :=
  core.size_of_nine Nine.plan Nine.plan_valid

theorem Critical.eighty_one (core : Critical G Q) : 81 ≤ Q.edgeFinset.card := by
  obtain ⟨v,hv,hd⟩ := core.large
  have lower := sum_le_sum (s := (active Q).erase v) (f := fun _ => 8)
    (g := fun x => Q.degree x) (fun x hx => core.positive x (mem_of_mem_erase hx))
  rw [sum_const,smul_eq_mul,card_erase_of_mem hv] at lower
  have total := sum_erase_add (active Q) (fun x => Q.degree x) hv
  rw [sum_degree_active] at total
  have := core.twenty
  omega

#print axioms Critical.twenty
#print axioms Critical.eighty_one
end Erdos151.Order67.G11Core
