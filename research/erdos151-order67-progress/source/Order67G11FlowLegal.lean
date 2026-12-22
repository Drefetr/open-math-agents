import Order67G11FlowSpec
import Order67G11LiveEight
import Order67G11LeafPayment
import Order67G11RemovalCaps

/-! Every residual live state obeys the numerical constraints with
the original dense count as an upper bound. -/
namespace Erdos151.Order67.G11Core.Flow
open Finset SimpleGraph G11 Generalisation12.Luna
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {R : Finset (Fin 67)} {u : Nat}

theorem dense_sum (G : SimpleGraph (Fin 67)) :
    (densePool G univ).card =
      ∑ v ∈ live G univ, if 9 ≤ G.degree v-bareDegree G v then 1 else 0 := by
  rw [← card_filter]
  refine congrArg Finset.card (Finset.ext ?_)
  intro v
  rw [mem_dense,mem_filter]

theorem excess_cap (hd : ∀ v, G.degree v ≤ 13) :
    poolExcess G ≤ 5*(densePool G univ).card := by
  rw [dense_sum,mul_sum]
  apply sum_le_sum
  intro y _
  have := hd y
  split <;> omega

theorem population (hd : ∀ v, G.degree v ≤ 13)
    (hc : Erdos151.Order67.highCount G = 23) :
    (live G univ).card ≤ 44 := by
  have := live_card_add_le G univ
  have := energy_high G hd
  omega

theorem eligibility (hd : ∀ v, G.degree v ≤ 13) (hu : (densePool G univ).card ≤ u)
    (ne : (live G R).Nonempty) (ht : (live G R).card ≤ 44)
    (he : (live G R).card + liveExcess G R + 9*Rᶜ.card ≤ 91) :
    Legal u Rᶜ.card (live G R).card (liveExcess G R) (liveDebt G R) := by
  have small := live_minimum_eight ne
  refine ⟨small.1,ht,he,?_,small.2,?_,?_,?_,?_,?_⟩
  · have parity := liveExcess_add G R
    rw [insideMarked_twice] at parity
    omega
  · exact sum_le_sum fun _ hx => (live_cost_le hd hx).1
  · have top := sum_le_sum (s:=live G R) fun _ hx => (live_cost_le hd hx).2
    rw [sum_const,smul_eq_mul,mul_comm] at top
    exact top
  · have before := liveExcess_mono G univ (subset_univ R)
    have := excess_le_pool G
    have := excess_cap hd
    omega
  · have := live_dense_eight G R
    omega
  · have := live_density_eight G R
    omega

theorem initial (hd : ∀ v, G.degree v ≤ 13) (hu : (densePool G univ).card ≤ u)
    (ne : (live G univ).Nonempty) (ht : (live G univ).card ≤ 44)
    (he : poolEnergy G ≤ 91) :
    Legal u 0 (live G univ).card (liveExcess G univ) (poolShortfall G) := by
  have := pool_add G
  have := excess_le_pool G
  simpa only [compl_univ,card_empty,liveDebt_univ] using
    (eligibility hd hu ne ht (by rw [compl_univ,card_empty]; omega))

#print axioms eligibility
#print axioms initial
end Erdos151.Order67.G11Core.Flow