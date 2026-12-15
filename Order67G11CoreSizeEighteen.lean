import Order67G11CoreSizeData
import Order67G11CoreSizePull

/-! A critical core has at least eight active vertices outside any closed
neighbourhood, and some vertex has degree at least nine. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph Orient
open scoped Classical

variable {n : Nat} {G Q : SimpleGraph (Fin n)}

theorem Critical.degree_add_nine (core : Critical G Q) (v : Fin n) :
    Q.degree v + 9 ≤ (active Q).card :=
  core.size_of_tree (by decide : 3 ≤ 7) (by decide) seven seven_checked v

theorem Critical.eighteen (core : Critical G Q) : 18 ≤ (active Q).card := by
  obtain ⟨v,_,hv⟩ := core.large
  have := core.degree_add_nine v
  omega

theorem Critical.seventy_three (core : Critical G Q) : 73 ≤ Q.edgeFinset.card := by
  obtain ⟨v,hv,hd⟩ := core.large
  have lower := sum_le_sum (s := (active Q).erase v) (f := fun _ => 8)
    (g := fun x => Q.degree x) (fun x hx => core.positive x (mem_of_mem_erase hx))
  rw [sum_const,smul_eq_mul,card_erase_of_mem hv] at lower
  have total := sum_erase_add (active Q) (fun x => Q.degree x) hv
  rw [sum_degree_active] at total
  have := core.eighteen
  omega

#print axioms Critical.degree_add_nine
#print axioms Critical.eighteen
#print axioms Critical.seventy_three
end Erdos151.Order67.G11Core
