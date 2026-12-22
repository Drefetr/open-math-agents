import Order67G11DoublePrice
import Order67G11TwentyFivePhysical

/-! Select the live vertex with minimum bare shortfall. A positive
minimum costs at least one unit at each of the 21 live vertices. -/
namespace Erdos151.Order67.G11.Double
open Finset SimpleGraph G11Core Generalisation12.Luna
open scoped Classical

variable {G : SimpleGraph (Fin 67)}

theorem small_requirement (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (X : ∀ v, SharedRoot G v 13)
    (ne : (live G univ).Nonempty) (tiny : poolExcess G ≤ 15) :
    TwentyFive.Satisfied G X reqSmall := by
  have hd (v) : G.degree v ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
  have debt := (pool_caps G hd ne).2.2.1
  obtain ⟨lo,pop⟩ := Surge.small_excess ne
  obtain ⟨x,hx,best⟩ := exists_min_image (live G univ) (fun y => 5-bareDegree G y) ne
  have price : 21*(5-bareDegree G x) ≤ poolShortfall G := by
    have sum := sum_le_sum best
    rw [sum_const,smul_eq_mul] at sum
    exact (Nat.mul_le_mul_right _ (live_minimum_eight ne).1).trans sum
  obtain ⟨e,le,_,paid,_⟩ := Surge.remove_one h4 cap X tiny hx
  constructor <;> simp [reqSmall,TwentyThree.Satisfied,TwentyFive.Requirement.row,
    TwentyThree.Requirement.evaluate]
  by_cases full : 5-bareDegree G x = 0 <;> omega

#print axioms small_requirement
end Erdos151.Order67.G11.Double
