import Order67G11SquareAverage
import Order67G11SquareBook

/-! Use the actual number of heavy vertices in the one-deletion case. -/
namespace Erdos151.Order67.G11.Frontier.Transfer
open Finset SimpleGraph G12 Generalisation12.Luna G11Core
open scoped Classical
variable {G : SimpleGraph (Fin 67)}


private theorem choose_root (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (X : ∀ v, SharedRoot G v 13) (ne : (live G univ).Nonempty) :
    ∃ x ∈ live G univ, ∃ c : Nat, c ≤ 25 ∧
      (∑ y ∈ (highSet G).filter (Bare G x), debit (bareDegree G y)) ≤ c ∧
      21*(5-bareDegree G x) ≤ poolShortfall G ∧
      (poolShortfall G ≤ 10 → 11*c ≤ 55+20*(Band.heavySet G).card ∧ ((Band.heavySet G).card = 5 → c ≤ 13)) := by
  have hd (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
  by_cases small : poolShortfall G ≤ 10
  · obtain ⟨x,hx,b,u,top,pay⟩ := average h4 cap X ne (a:=11) (by decide) (by omega)
    refine ⟨x,hx,min 25 (5+2*u),Nat.min_le_left _ _,le_min (loss_small hd hx) pay,
      by omega,fun _ => ?_⟩
    constructor <;> omega
  obtain ⟨x,hx,best⟩ := exists_min_image (live G univ) (fun y => 5-bareDegree G y) ne
  refine ⟨x,hx,25,le_rfl,loss_small hd hx,?_,fun h => (small h).elim⟩
  have sum := sum_le_sum best
  rw [sum_const,smul_eq_mul] at sum
  exact (Nat.mul_le_mul_right _ (live_minimum_eight ne).1).trans sum

private theorem bound (x e d c y p w r : Nat)
    (lo : 5 ≤ x) (hi : x ≤ 26) (pos : 8 ≤ d)
    (one : y ≤ 26+3*x) (two : 5*y+11*x ≤ 78+2*p)
    (low : 312 ≤ e) (wd : 3*(36+4*e) ≤ w + 12*r)
    (loss : c ≤ 25) (price : 21*r ≤ d) (small : d ≤ 10 → 11*c ≤ 55+20*x ∧ (x=5 → c ≤ 13))
    (l12 : e = 312 → p ≤ 57+c) (l13 : e = 313 → p ≤ 89+c)
    (l14 : e = 314 → p ≤ 115+c) (l15 : e = 315 → p ≤ 140+c)
    (l16 : e = 316 → p ≤ 211+c) :
    76800 + 15*y ≤ 20*w+30*d := by
  have room : 240*r + 240 ≤ 30*d := by
    by_cases g : r = 0 <;> omega
  by_cases bottom : e = 312
  · specialize l12 bottom
    have : y ≤ 37 := by omega
    by_cases h : d ≤ 10
    · specialize small h
      have : y ≤ 32 := by by_cases b : x=5 <;> omega
      omega
    by_cases r0 : r = 0 <;> omega
  by_cases next : e = 313
  · specialize l13 next
    have : y ≤ 48 := by omega
    omega
  by_cases c14 : e = 314
  · specialize l14 c14
    have : y ≤ 64 := by omega
    omega
  by_cases c15 : e = 315
  · specialize l15 c15
    have : y ≤ 80 := by omega
    omega
  by_cases c16 : e = 316
  · specialize l16 c16
    have : y ≤ 96 := by omega
    omega
  omega

theorem square_wide (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (X : ∀ v, SharedRoot G v 13) (hc : Erdos151.Order67.highCount G = 26)
    (heavy : 4 ≤ (Band.heavySet G).card) (ne : (live G univ).Nonempty)
    (tiny : poolExcess G ≤ 15) :
    77364 + 15 * Y G ≤ 20 * Flow.afterLeaves X + 53*poolExcess G +
      28*(densePool G univ).card + 30*poolShortfall G := by
  by_cases eq : (Band.heavySet G).card = 4
  · exact square_book h4 cap X hc eq ne tiny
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
  obtain ⟨x,hx,c,loss,pay,price,small⟩ := choose_root h4 cap X ne
  obtain ⟨e,low,wd,l12,l13,l14,l15,l16⟩ := debit_book h4 cap X tiny hx pay
  obtain ⟨one,two,_⟩ := y_bounds hc (Surge.bare_bound hd)
  have hi : (Band.heavySet G).card ≤ 26 := (card_le_card (Band.heavy_subset G)).trans hc.le
  have := bound _ _ _ _ _ _ _ _ (by omega : 5 ≤ (Band.heavySet G).card) hi
    (by omega : 8 ≤ poolShortfall G) one two low wd loss price small l12 l13 l14 l15 l16
  omega

#print axioms square_wide
end Erdos151.Order67.G11.Frontier.Transfer
