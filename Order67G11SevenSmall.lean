import Order67G11SevenTerms
import Order67G11ThirdSix
import Order67G11ExtendedAccounting

/-! Combine the corrected weight with the minimum excess and the
lower bound on the sum of the excess and the dense population. -/
namespace Erdos151.Order67.G11.Seven
open SimpleGraph Finset G11Core Frontier.Transfer Generalisation12.Luna
open scoped Classical

theorem small (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (h4 : G.CliqueFree 4) (cap : ∀ S, Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 26) (he : (Band.heavySet G).card ≤ 7)
    (ne : (live G univ).Nonempty) (tiny : poolExcess G ≤ 15) :
    TwentyFive.Satisfied G X (Extended.raised G reqSmall7 levy) := by
  have weight := square_book_seven h4 cap X hc he ne tiny
  obtain ⟨lo,mass⟩ := Surge.small_excess ne
  constructor <;>
    simp [Extended.raised,reqSmall7,TwentyThree.Satisfied,TwentyFive.Requirement.row,
      TwentyThree.Requirement.evaluate,levy,← mul_sum]
  omega

#print axioms small
end Erdos151.Order67.G11.Seven
