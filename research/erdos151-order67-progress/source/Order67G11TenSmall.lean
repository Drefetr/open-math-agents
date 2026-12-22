import Order67G11TenBalance
import Order67G11ForkBook

/-! Below sixteen units of excess either the hit set is empty,
its size can be priced against the vertices with at least twelve
bare neighbours, or the stronger lower bound on width applies. -/
namespace Erdos151.Order67.G11.Ten
open SimpleGraph Finset G12 G11Core Frontier.Transfer Generalisation12.Luna
open Fork (hits five richSet)
open Nine (tax reqHit9)
open scoped Classical

theorem small_cases (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (h4 : G.CliqueFree 4) (cap : ∀ S, Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 26) (he : (Band.heavySet G).card ≤ 10)
    (h3 : Third.IncludesThree G)
    (ne : (live G univ).Nonempty) (tiny : poolExcess G ≤ 15) :
    TwentyFive.Satisfied G X (Eight.assessment G reqNoHit10 (tax true)) ∨
    (Within G ∧ TwentyFive.Satisfied G X (Eight.assessment G reqHit9 (tax true))) ∨
    TwentyFive.Satisfied G X (Eight.assessment G reqMany10 (tax true)) := by
  have hd (z : Fin 67) : G.degree z ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 z)
  obtain ⟨lo,mass⟩ := Surge.small_excess ne
  have debt := (pool_caps G hd ne).2.2.1
  by_cases hit : (hits G).Nonempty
  · right
    obtain ⟨_,cost⟩ := Fork.book_rich h4 cap X h3 hc he tiny hit
    split at cost
    · right
      constructor <;> simp [Eight.assessment,Eight.assess,reqMany10,tax,Seven.levy,← mul_sum,
        TwentyThree.Satisfied,TwentyFive.Requirement.row,TwentyThree.Requirement.evaluate]
      omega
    · left
      refine ⟨by unfold Within; omega,?_⟩
      constructor <;> simp [Eight.assessment,Eight.assess,reqHit9,tax,Seven.levy,← mul_sum,
        TwentyThree.Satisfied,TwentyFive.Requirement.row,TwentyThree.Requirement.evaluate]
      omega
  left
  have none : ¬ Surge.Hit G := fun ⟨v,mem,_,b,t⟩ =>
    hit ⟨v,mem_filter.mpr ⟨mem_filter.mpr ⟨mem,b⟩,t⟩⟩
  have cost := Fork.ordinary_ten h4 cap X h3 hc he tiny ne
  constructor <;> simp [Eight.assessment,Eight.assess,reqNoHit10,tax,Seven.levy,← mul_sum,
    TwentyThree.Satisfied,TwentyFive.Requirement.row,TwentyThree.Requirement.evaluate,none]
  omega

#print axioms small_cases
end Erdos151.Order67.G11.Ten
