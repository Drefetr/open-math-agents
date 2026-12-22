import Order67G11TwentyFiveRequirements
import Order67G11TwentyFivePhysical
import Order67G11Surge

/-! Select a numerical requirement using the actual live set. At low
excess the presence of a specific degree-thirteen vertex determines
the deletion. At intermediate excess the odd-degree price determines
whether the stronger payment is available. -/
namespace Erdos151.Order67.G11.TwentyFive
open Finset SimpleGraph Generalisation12.Luna G11Core
open scoped Classical

def alternatives : List Requirement :=
  [reqW0,reqW1,reqW2,reqNO0,reqNO1,reqNO2,reqM0,reqM1,reqN0,reqN1,reqL0,reqE0]

variable (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (h4 : G.CliqueFree 4) (cap : ∀ S, Erdos151.Order67.Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 25) (ne : (live G univ).Nonempty)
include h4 cap ne

private theorem small (tiny : poolExcess G ≤ 15) :
    ∃ r ∈ alternatives, Satisfied G X r := by
  obtain ⟨lo,both,e,le,hi,hit|miss⟩ := Surge.small h4 cap X ne tiny
  · obtain ⟨_,paid,tri⟩ := hit
    rcases le.eq_or_lt with a|a
    · have := tri (by omega)
      refine ⟨reqW0, by simp [alternatives], ?_⟩
      constructor <;>
        simp [TwentyThree.Satisfied,Requirement.row,TwentyThree.Requirement.evaluate,reqW0] <;>
        omega
    rcases hi.eq_or_lt with b|b
    · refine ⟨reqW2, by simp [alternatives], ?_⟩
      constructor <;>
        simp [TwentyThree.Satisfied,Requirement.row,TwentyThree.Requirement.evaluate,reqW2]
      omega
    have := tri b
    refine ⟨reqW1, by simp [alternatives], ?_⟩
    constructor <;>
      simp [TwentyThree.Satisfied,Requirement.row,TwentyThree.Requirement.evaluate,reqW1] <;>
      omega
  · obtain ⟨none,paid,tri⟩ := miss
    rcases le.eq_or_lt with a|a
    · have := tri (by omega)
      refine ⟨reqNO0, by simp [alternatives], ?_⟩
      constructor <;>
        simp [TwentyThree.Satisfied,Requirement.row,TwentyThree.Requirement.evaluate,reqNO0,none] <;>
        omega
    rcases hi.eq_or_lt with b|b
    · refine ⟨reqNO2, by simp [alternatives], ?_⟩
      constructor <;>
        simp [TwentyThree.Satisfied,Requirement.row,TwentyThree.Requirement.evaluate,reqNO2,none]
      omega
    have := tri b
    refine ⟨reqNO1, by simp [alternatives], ?_⟩
    constructor <;>
      simp [TwentyThree.Satisfied,Requirement.row,TwentyThree.Requirement.evaluate,reqNO1,none] <;>
      omega

include hc

private theorem middle (lo : 16 ≤ poolExcess G) (hi : poolExcess G ≤ 49) :
    ∃ r ∈ alternatives, Satisfied G X r := by
  obtain ⟨v,paid,odd,a,b⟩ := Surge.middle h4 cap hc X ne lo hi
  by_cases h : poolExcess G ≤ 27
  · have := a h
    by_cases c : Pair.total G .odd ≤ 60
    · refine ⟨reqM0, by simp [alternatives], ?_⟩
      constructor <;>
        simp [TwentyThree.Satisfied,Requirement.row,TwentyThree.Requirement.evaluate,reqM0] <;>
        omega
    have gain := odd (by omega)
    refine ⟨reqM1, by simp [alternatives], ?_⟩
    constructor <;>
      simp [TwentyThree.Satisfied,Requirement.row,TwentyThree.Requirement.evaluate,reqM1]
    omega
  · have := b (by omega)
    by_cases c : Pair.total G .odd ≤ 60
    · refine ⟨reqN0, by simp [alternatives], ?_⟩
      constructor <;>
        simp [TwentyThree.Satisfied,Requirement.row,TwentyThree.Requirement.evaluate,reqN0] <;>
        omega
    have gain := odd (by omega)
    refine ⟨reqN1, by simp [alternatives], ?_⟩
    constructor <;>
      simp [TwentyThree.Satisfied,Requirement.row,TwentyThree.Requirement.evaluate,reqN1]
    omega

theorem one_requirement : ∃ r ∈ alternatives, Satisfied G X r := by
  by_cases tiny : poolExcess G ≤ 15
  · exact small G X h4 cap ne tiny
  by_cases mid : poolExcess G ≤ 49
  · exact middle G X h4 cap hc ne (by omega) mid
  by_cases big : 100 ≤ poolEnergy G
  · refine ⟨reqE0, by simp [alternatives], ?_⟩
    constructor <;>
      simp [TwentyThree.Satisfied,Requirement.row,TwentyThree.Requirement.evaluate,reqE0]
    omega
  have := Surge.late h4 cap hc X ne (by omega) (by omega)
  refine ⟨reqL0, by simp [alternatives], ?_⟩
  constructor <;>
    simp [TwentyThree.Satisfied,Requirement.row,TwentyThree.Requirement.evaluate,reqL0]
  omega

#print axioms one_requirement
end Erdos151.Order67.G11.TwentyFive
