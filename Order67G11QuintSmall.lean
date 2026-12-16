import Order67G11QuintTerms
import Order67G11SquareFive
import Order67G11ExtendedAccounting

/-! Convert the deletion bound into the exact amount subtracted
by the local numerical tests. Low vertices have zero weight. -/
namespace Erdos151.Order67.G11.Quint
open Finset SimpleGraph Generalisation12.Luna G11Core G12
open scoped Classical

theorem levy_sum (G : SimpleGraph (Fin 67)) :
    ∑ v, levy (bareDegree G v) = 60 * Pair.total G .square := by
  simp only [levy,← mul_sum]
  apply congrArg (fun x : Nat => 60*x)
  unfold Pair.total
  refine Eq.symm (sum_subset (subset_univ _) ?_)
  intro v _ low
  have h : bareDegree G v < 6 := Nat.lt_of_not_ge (fun e => low (mem_filter.mpr ⟨mem_univ _,e⟩))
  simp [Pair.Shape.weight,show bareDegree G v - 9 = 0 by omega]

theorem small (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13) (h4 : G.CliqueFree 4)
    (cap : ∀ S, Safe G S → S.card ≤ 13) (hc : Erdos151.Order67.highCount G = 26)
    (he : (Band.heavySet G).card = 5) (ne : (live G univ).Nonempty)
    (tiny : poolExcess G ≤ 15) :
    TwentyFive.Satisfied G X (Extended.raised G reqSmall5 (fun _ => levy)) := by
  have h := Frontier.Transfer.square_five h4 cap X hc he ne tiny
  constructor <;> simp [Extended.raised,reqSmall5,TwentyThree.Satisfied,TwentyFive.Requirement.row,
    TwentyThree.Requirement.evaluate,levy_sum]
  omega

#print axioms small
end Erdos151.Order67.G11.Quint
