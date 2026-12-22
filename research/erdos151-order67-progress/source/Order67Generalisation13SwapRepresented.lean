import Order67Generalisation13SwapLabels
import Order67Generalisation13SwapPhysical

/-! Count the represented neighbours without replacing any physical contact set. -/
namespace Erdos151.Order67.G13.Swap
open Finset SimpleGraph
open scoped Classical
variable {G : Graph} {v : Fin 67} {A : Finset (Fin 67)}

theorem represented_count (atS : ∀ i∈G.neighborFinset v, (groupAt G v A i).card≤1) :
    (represented G v A).card=(missed G v A).card := by
  classical
  have z : (∑ x∈missed G v A,eligibleCount G v x)=(missed G v A).card := by
    rw [sum_congr rfl (g:=fun _ => 1) (fun x hx => (mem_filter.mp hx).2.1)]
    simp
  have eq : (∑ x∈missed G v A,eligibleCount G v x)=
      ∑ i∈G.neighborFinset v,(groupAt G v A i).card := by
    simp only [groupAt,eligibleCount,card_filter]
    exact sum_comm
  rw [←z,eq,represented,card_filter]
  apply sum_congr rfl
  intro i hi
  have := atS i hi
  split
  · rename_i ne
    have := card_pos.mpr ne
    omega
  · rename_i no
    have : ¬0<(groupAt G v A i).card := fun h => no (card_pos.mp h)
    omega

theorem represented_bounds (rt : Root G v) (ba : Basis G v A)
    (atS : ∀ i∈G.neighborFinset v, (groupAt G v A i).card≤1)
    (small : ∀ a∈A, (fibre G v A a).card≤ inner G v a) :
    8≤(represented G v A).card ∧ (missed G v A).card≤9 := by
  have bd (a) (ha : a∈A) : load G v a+(fibre G v A a).card≤13 :=
    (Nat.add_le_add_left (small a ha) _).trans (rt.anchor_bounds ba ha).2
  have hi := sum_le_sum bd
  rw [sum_const,smul_eq_mul,ba.size] at hi
  have lo := census rt ba (positive_score rt ba)
  have eq := represented_count atS
  have sub : (represented G v A).card≤(G.neighborFinset v).card := card_le_card (filter_subset _ _)
  rw [G.card_neighborFinset_eq_degree,rt.deg] at sub
  omega

#print axioms represented_count
#print axioms represented_bounds
end Erdos151.Order67.G13.Swap
