import Order67G11SquareAverage
import Order67G11SquareDelete
import Order67G11FrontierWeights

/-! Direct square weight at the five-heavy frontier. A small bare
shortfall forces the comparison with 312 edges to have cheap deletions. -/
namespace Erdos151.Order67.G11.Frontier.Transfer
open Finset SimpleGraph G12 Generalisation12.Luna G11Core
open scoped Classical
variable {G : SimpleGraph (Fin 67)}

theorem square_five (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (X : ∀ v, SharedRoot G v 13) (hc : Erdos151.Order67.highCount G = 26)
    (x5 : (Band.heavySet G).card = 5) (ne : (live G univ).Nonempty)
    (tiny : poolExcess G ≤ 15) :
    154088 + 20*Pair.total G .square ≤ 40*Flow.afterLeaves X + 66*poolExcess G +
      48*(densePool G univ).card + 75*poolShortfall G := by
  have hd (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
  have debt := (pool_caps G hd ne).2.2.1
  obtain ⟨lo,_⟩ := Surge.small_excess ne
  have mass : 18 ≤ poolExcess G + 2*(densePool G univ).card := by
    have := live_dense_eight G univ
    have := (live_minimum_eight ne).1
    have := excess_le_pool G
    have := dense_five ne
    omega
  have lim : Pair.total G .square ≤ 91 := by
    have h := total_le G .square (fun _ => Nat.min_le_right _ _)
    omega
  have cheap_step (a : Nat) (p : 0 < a) (enough : poolShortfall G + a ≤ 21) :
      3*1284 ≤ Flow.afterLeaves X ∧
      (3*1288 ≤ Flow.afterLeaves X ∨ ∃ u, a*u ≤ 50 ∧ Pair.total G .square ≤ 62+2*u) := by
    obtain ⟨x,hx,b,u,top,pay⟩ := average h4 cap X ne p enough
    obtain ⟨e,l,w,c,_⟩ := debit_book h4 cap X tiny hx pay
    refine ⟨by omega,?_⟩
    by_cases bottom : e = 312
    · exact Or.inr ⟨u,by omega,by omega⟩
    left;omega
  by_cases e8 : poolShortfall G ≤ 8
  · obtain ⟨_,_|⟨u,t,_⟩⟩ := cheap_step 13 (by decide) (by omega) <;> omega
  by_cases e10 : poolShortfall G ≤ 10
  · obtain ⟨_,_|⟨u,t,_⟩⟩ := cheap_step 11 (by decide) (by omega) <;> omega
  by_cases e11 : poolShortfall G ≤ 11
  · obtain ⟨_,_|⟨u,t,_⟩⟩ := cheap_step 10 (by decide) (by omega) <;> omega
  obtain ⟨x,hx,best⟩ := exists_min_image (live G univ) (fun y => 5-bareDegree G y) ne
  have price : 21*(5-bareDegree G x) ≤ poolShortfall G := by
    have sum := sum_le_sum best
    rw [sum_const,smul_eq_mul] at sum
    exact (Nat.mul_le_mul_right _ (live_minimum_eight ne).1).trans sum
  obtain ⟨e,l,w,c,_⟩ := debit_book h4 cap X tiny hx (loss_small hd hx)
  by_cases full : 5-bareDegree G x = 0 <;> omega

#print axioms square_five
end Erdos151.Order67.G11.Frontier.Transfer
