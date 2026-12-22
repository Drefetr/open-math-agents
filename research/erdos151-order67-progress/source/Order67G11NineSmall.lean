import Order67G11NineScan
import Order67G11ForkBook
import Order67G11EightAccounting

/-! A hit is a live vertex with five bare contacts, three of
them high. Its degree is forced by membership in the live set. -/
namespace Erdos151.Order67.G11.Nine
open SimpleGraph Finset G12 G11Core Frontier.Transfer Generalisation12.Luna
open Fork (hits five)
open scoped Classical

theorem small (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (h4 : G.CliqueFree 4) (cap : ∀ S, Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 26) (he : (Band.heavySet G).card ≤ 9)
    (h3 : Third.IncludesThree G)
    (ne : (live G univ).Nonempty) (tiny : poolExcess G ≤ 15) :
    TwentyFive.Satisfied G X (Eight.assessment G reqHit9 (tax true)) ∨
    TwentyFive.Satisfied G X (Eight.assessment G reqNoHit9 (tax true)) := by
  have hd (z : Fin 67) : G.degree z ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 z)
  obtain ⟨lo,mass⟩ := Surge.small_excess ne
  have debt := (pool_caps G hd ne).2.2.1
  by_cases hit : (hits G).Nonempty
  · left
    obtain ⟨_,cost⟩ := Fork.book h4 cap X h3 hc he tiny hit
    constructor <;> simp [Eight.assessment,Eight.assess,reqHit9,tax,Seven.levy,← mul_sum,
      TwentyThree.Satisfied,TwentyFive.Requirement.row,TwentyThree.Requirement.evaluate]
    split at cost <;> omega
  right
  have none : ¬ Surge.Hit G := fun ⟨v,mem,_,b,t⟩ =>
    hit ⟨v,mem_filter.mpr ⟨mem_filter.mpr ⟨mem,b⟩,t⟩⟩
  have cost := Fork.ordinary h4 cap X h3 hc he tiny ne
  constructor <;> simp [Eight.assessment,Eight.assess,reqNoHit9,tax,Seven.levy,← mul_sum,
    TwentyThree.Satisfied,TwentyFive.Requirement.row,TwentyThree.Requirement.evaluate,none]
  omega

#print axioms small
end Erdos151.Order67.G11.Nine
