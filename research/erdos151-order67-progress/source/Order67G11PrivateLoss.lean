import Order67G11PrivateRows

/-! After setting aside the outsiders with more than two bare
contacts, each excess unit removes at most one assigned pair and
at most three bare contacts. -/
namespace Erdos151.Order67.G11.PrivatePath
open Finset SimpleGraph G12
open scoped Classical
local notation "V" => Fin 67

variable {G : SimpleGraph V} {v : V} {p : V → V} {X : Finset V} {ends : V → Finset V}
local notation "S" => G.neighborFinset v

namespace Assignment
variable (h : Assignment G v p X ends)
include h

theorem losses :
    40 ≤ X.card + Repair.excess G v ∧
    (∑ i ∈ S, loss G v p X i) ≤ 3*Repair.excess G v := by
  let J := skipped G v p X
  have size : J.card + X.card = 40 := by
    unfold J skipped
    rw [card_sdiff_add_card_eq_card h.rest,card_sdiff_of_subset h.priv_image,
      card_image_of_injOn h.priv_inj,h.cardS,coverOutsiders_card,h.size]
  have sub : J ⊆ coverOutsiders G v := fun x hx => (mem_sdiff.mp (mem_sdiff.mp hx).1).1
  have le : (∑ x ∈ J, (contactB G v x - 2)) ≤ Repair.excess G v :=
    sum_le_sum_of_subset sub
  have many := sum_le_sum (s:=J) (fun x hx =>
    show 1 ≤ contactB G v x - 2 by have := h.many x hx; omega)
  rw [sum_const,smul_eq_mul,mul_one] at many
  refine ⟨by omega,?_⟩
  have eq : (∑ i ∈ S, loss G v p X i) = ∑ x ∈ J, contactB G v x := by
    simp only [loss,contactB,card_filter,J]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
    rw [show Bare G i x ↔ Bare G x i from ⟨rev,rev⟩]
  have bound := sum_le_sum (s:=J) (fun x hx =>
    show contactB G v x ≤ 3*(contactB G v x - 2) by have := h.many x hx; omega)
  rw [← mul_sum] at bound
  omega

theorem usable : 186 + 2*Repair.excess G v ≤
    (∑ i ∈ S, (row G v p X ends i).a) + 2*(∑ i ∈ S, loss G v p X i) := by
  rw [mul_sum,← sum_add_distrib]
  apply h.total.trans
  apply sum_le_sum
  intro i _
  by_cases b : Bare G v i <;> simp [Row.a,row,b] <;> omega

#print axioms losses
end Assignment
end Erdos151.Order67.G11.PrivatePath
