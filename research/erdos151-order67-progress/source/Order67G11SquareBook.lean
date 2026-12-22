import Order67G11SquareDelete
import Order67G11SquareY

/-! A width bound for the small-excess case with exactly four heavy
vertices. The residual comparison of order 66 retains its square constraint. -/
namespace Erdos151.Order67.G11.Frontier.Transfer
open Finset SimpleGraph G12 Generalisation12.Luna G11Core
open scoped Classical
variable {G : SimpleGraph (Fin 67)}

theorem square_book (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (X : ∀ v, SharedRoot G v 13) (hc : Erdos151.Order67.highCount G = 26)
    (x4 : (Band.heavySet G).card = 4) (ne : (live G univ).Nonempty)
    (tiny : poolExcess G ≤ 15) :
    77364 + 15 * Y G ≤ 20 * Flow.afterLeaves X + 53*poolExcess G +
      28*(densePool G univ).card + 30*poolShortfall G := by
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
  obtain ⟨top,low⟩ := y_limit hc x4 (Surge.bare_bound hd)
  by_cases small : poolShortfall G ≤ 10
  · obtain ⟨x,hx,b,d⟩ := cheap h4 cap X ne x4 small
    obtain ⟨a,l⟩ := delete_one h4 cap X tiny hx
    have := l b d
    omega
  obtain ⟨x,hx,best⟩ := exists_min_image (live G univ) (fun y => 5-bareDegree G y) ne
  have price : 21*(5-bareDegree G x) ≤ poolShortfall G := by
    have sum := sum_le_sum best
    rw [sum_const,smul_eq_mul] at sum
    exact (Nat.mul_le_mul_right _ (live_minimum_eight ne).1).trans sum
  have := (delete_one h4 cap X tiny hx).1
  by_cases full : 5-bareDegree G x = 0 <;> omega

#print axioms square_book
end Erdos151.Order67.G11.Frontier.Transfer
