import Order67G11RemovalChain

/-! Joint constraints on the original degree sums and any one critical
graph. They hold before choosing either of the two deletion sequences. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph Generalisation12.Luna
open scoped Classical

variable {n : Nat} (G : SimpleGraph (Fin n))

theorem markedMass_le (Q : SimpleGraph (Fin n)) :
    markedMass G Q ≤ 9 * initialExcess G := by
  unfold markedMass initialExcess
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (active Q))
    (fun _ _ _ => Nat.zero_le _))
  apply sum_le_sum
  intro y _
  split <;> omega

theorem excess_le_shortfall (hd : ∀ x, G.degree x ≤ 13) :
    initialExcess G ≤ bareShortfall G := by
  unfold initialExcess bareShortfall
  apply sum_le_sum
  intro x _
  have := hd x
  split <;> omega

theorem excess_two {Q : SimpleGraph (Fin n)} (c : Critical G Q) : 2 ≤ initialExcess G := by
  obtain ⟨x,hx,_⟩ := c.large
  exact (live_minimum (show (live G univ).Nonempty from
    ⟨x,c.live (subset_univ _) hx⟩)).2.1.trans (liveExcess_le G univ)

theorem energy_high (hd : ∀ x, G.degree x ≤ 13) :
    initialEnergy G + Erdos151.Order67.highCount G ≤ n + initialExcess G := by
  have eq : Erdos151.Order67.highCount G = ∑ x, if 6 ≤ bareDegree G x then 1 else 0 := by
    simp [Erdos151.Order67.highCount]
  unfold initialEnergy initialExcess
  rw [eq,← sum_add_distrib]
  have one : n = ∑ _x : Fin n, 1 := by simp
  conv_rhs => lhs; rw [one]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have := hd x
  split <;> omega

theorem removal_caps {G Q : SimpleGraph (Fin 67)}
    (hd : ∀ x, G.degree x ≤ 13) (hc : Erdos151.Order67.highCount G = 20)
    (c : Critical G Q) :
    9 ≤ markedMass G Q ∧ markedMass G Q ≤ 9 * initialExcess G ∧
      initialExcess G ≤ bareShortfall G ∧ 2 ≤ initialExcess G ∧
      initialEnergy G ≤ 47 + initialExcess G := by
  have := energy_high G hd
  exact ⟨c.mass_positive,markedMass_le _ _,excess_le_shortfall G hd,excess_two G c,by omega⟩

#print axioms removal_caps
end Erdos151.Order67.G11Core
