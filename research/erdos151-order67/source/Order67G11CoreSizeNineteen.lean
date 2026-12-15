import Order67G11CoreSizeEightData
import Order67G11CoreSizeEightBridge

/-! A critical core has at least nine active vertices outside any closed
neighbourhood, and some vertex has degree at least nine. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph Orient
open scoped Classical

variable {n : Nat} {G Q : SimpleGraph (Fin n)}

theorem Critical.degree_add_ten (core : Critical G Q) (v : Fin n) :
    Q.degree v + 10 ≤ (active Q).card :=
  core.size_of_eight Eight.plan Eight.plan_valid v

theorem Critical.nineteen (core : Critical G Q) : 19 ≤ (active Q).card := by
  obtain ⟨v,_,hv⟩ := core.large
  have := core.degree_add_ten v
  omega

theorem Critical.seventy_seven (core : Critical G Q) : 77 ≤ Q.edgeFinset.card := by
  obtain ⟨v,hv,hd⟩ := core.large
  have lower := sum_le_sum (s := (active Q).erase v) (f := fun _ => 8)
    (g := fun x => Q.degree x) (fun x hx => core.positive x (mem_of_mem_erase hx))
  rw [sum_const,smul_eq_mul,card_erase_of_mem hv] at lower
  have total := sum_erase_add (active Q) (fun x => Q.degree x) hv
  rw [sum_degree_active] at total
  have := core.nineteen
  omega

#print axioms Critical.degree_add_ten
#print axioms Critical.nineteen
#print axioms Critical.seventy_seven
end Erdos151.Order67.G11Core
