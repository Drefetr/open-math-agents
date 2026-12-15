import Order67G11CoreSizeTenBridge
import Order67G11CoreSizeTenData

/-! A minimal noncolourable K4-free core has at least 21 active
vertices and 85 edges. The ten-position search is checked by the kernel. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph
open scoped Classical
variable {n : Nat} {G Q : SimpleGraph (Fin n)}

theorem Critical.twenty_one (core : Critical G Q) : 21 ≤ (active Q).card :=
  core.size_of_ten Ten.plan Ten.plan_valid

theorem Critical.eighty_five (core : Critical G Q) : 85 ≤ Q.edgeFinset.card := by
  obtain ⟨v,hv,hd⟩ := core.large
  have lower := sum_le_sum (s := (active Q).erase v) (f := fun _ => 8)
    (g := fun x => Q.degree x) (fun x hx => core.positive x (mem_of_mem_erase hx))
  rw [sum_const,smul_eq_mul,card_erase_of_mem hv] at lower
  have total := sum_erase_add (active Q) (fun x => Q.degree x) hv
  rw [sum_degree_active] at total
  have := core.twenty_one
  omega

#print axioms Critical.twenty_one
#print axioms Critical.eighty_five
end Erdos151.Order67.G11Core
