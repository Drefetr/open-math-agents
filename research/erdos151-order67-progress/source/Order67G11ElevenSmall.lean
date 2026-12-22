import Order67G11LampWidth
import Order67G11NineScan
import Order67G11EightAccounting
import Order67G11TwentyFivePhysical

/-! Below sixteen units of excess the eleven-heavy structural
dichotomy gives one of the three small-branch requirements. -/
namespace Erdos151.Order67.G11.Eleven
open SimpleGraph Finset G12 G11Core Frontier.Transfer Generalisation12.Luna
open Fork (hits five)
open Nine (tax reqHit9)
open Erdos151.Order67.G11.Frontier.Transfer.Third (rich)
open scoped Classical

theorem small_cases (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (h4 : G.CliqueFree 4) (cap : ∀ S, Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 26) (he : (Band.heavySet G).card ≤ 11)
    (h3 : Third.IncludesThree G)
    (ne : (live G univ).Nonempty) (tiny : poolExcess G ≤ 15) :
    TwentyFive.Satisfied G X (Eight.assessment G reqNoHit11 (tax true)) ∨
    ((∀ v, flag (live G univ) v = true → G.degree v = 13 → bareDegree G v = 5 →
        highBareContacts G v = 3 →
        3 ≤ (univ.filter (rich G v)).card) ∧
      TwentyFive.Satisfied G X (Eight.assessment G reqHit11 (tax true))) ∨
    TwentyFive.Satisfied G X (Eight.assessment G reqMany11 (tax true)) := by
  have w := Lamp.width (G := G) h4 cap X h3 hc (by omega) ne tiny
  dsimp only at w
  rcases w with many | ⟨allRich,hit⟩ | ⟨none,miss⟩
  · right; right
    constructor <;> simp [Eight.assessment,Eight.assess,reqMany11,tax,Seven.levy,← mul_sum,
      TwentyThree.Satisfied,TwentyFive.Requirement.row,TwentyThree.Requirement.evaluate]
    omega
  · right; left
    refine ⟨?_,?_⟩
    · intro v hv hd hb ht
      have live : v ∈ live G univ := by simpa [flag] using hv
      have hitMem : v ∈ hits G :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨live,hb⟩,ht⟩
      exact allRich v hitMem
    · constructor <;> simp [Eight.assessment,Eight.assess,reqHit11,tax,Seven.levy,← mul_sum,
        TwentyThree.Satisfied,TwentyFive.Requirement.row,TwentyThree.Requirement.evaluate]
      omega
  · left
    have noHit : ¬ Surge.Hit G := fun ⟨v,mem,_,b,t⟩ =>
      none ⟨v,mem_filter.mpr ⟨mem_filter.mpr ⟨mem,b⟩,t⟩⟩
    constructor <;> simp [Eight.assessment,Eight.assess,reqNoHit11,tax,Seven.levy,← mul_sum,
      TwentyThree.Satisfied,TwentyFive.Requirement.row,TwentyThree.Requirement.evaluate,noHit]
    omega

#print axioms small_cases
end Erdos151.Order67.G11.Eleven
