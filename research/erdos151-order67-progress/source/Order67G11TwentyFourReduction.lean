import Order67G11TwentyFourPhysical
import Order67G11Tide
import Order67G11TideStart

/-! For a noncolourable graph use the same live set, excess and
shortfall in the physical transition rule and the five alternatives. -/
namespace Erdos151.Order67.G11.TwentyFour
open Finset SimpleGraph RootedColoring Generalisation12.Luna G11Core
open scoped Classical

private theorem sufficient {t E D u w M : Nat} (paid : 3*w ≤ M)
    (bound : 32446 ≤ 25*w+31*E+10*u+6*D ∨
      39806 ≤ 30*w+23*(t+E)+12*E+18*u+18*D ∨
      33132 ≤ 25*w+13*(t+E)+20*E+17*u+15*D ∨
      40826 ≤ 30*w+20*(t+E)+36*E+17*u+22*D) :
    reqA.target ≤ reqA.evaluate M (t+E) E u D ∨
    reqB.target ≤ reqB.evaluate M (t+E) E u D ∨
    reqC.target ≤ reqC.evaluate M (t+E) E u D ∨
    reqD.target ≤ reqD.evaluate M (t+E) E u D ∨
    reqE.target ≤ reqE.evaluate M (t+E) E u D := by
  simp only [TwentyThree.Requirement.evaluate,reqA,reqB,reqC,reqD,reqE]
  omega

private theorem large_energy {T : Nat} (h : 100 ≤ T) (M E u D : Nat) :
    reqE.target ≤ reqE.evaluate M T E u D := by
  simp only [reqE,TwentyThree.Requirement.evaluate,Nat.zero_mul,Nat.zero_add,Nat.add_zero]
  omega

theorem one_requirement (cover : Tide.firstStart.Covers)
    (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (h4 : G.CliqueFree 4) (cap : ∀ S, Erdos151.Order67.Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 24)
    (noncolourable : ¬ ∃ c, GoodEdgeColoring (markedGraph (labelOriginal G)) c) :
    (live G univ).Nonempty ∧
      (TwentyThree.Satisfied G X reqA ∨ TwentyThree.Satisfied G X reqB ∨
        TwentyThree.Satisfied G X reqC ∨ TwentyThree.Satisfied G X reqD ∨ TwentyThree.Satisfied G X reqE) := by
  have hd (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
  obtain ⟨Q,c⟩ := exists_critical G h4 noncolourable
  obtain ⟨v,hv,_⟩ := c.large
  have ne : (live G univ).Nonempty := ⟨v,c.live (subset_univ _) hv⟩
  refine ⟨ne,?_⟩
  by_cases big : 100 ≤ poolEnergy G
  · exact .inr (.inr (.inr (.inr (large_energy big _ _ _ _))))
  have he : poolEnergy G ≤ 99 := by omega
  have pop := Tide.population hd hc
  have legal := Tide.initial hd le_rfl ne pop he
  have upper := excess_le_pool G
  have dense := Flow.excess_cap hd
  have active := card_le_card (show densePool G univ ⊆ live G univ from sdiff_subset)
  obtain ⟨_,mass,ed,_,dt⟩ := pool_caps G hd ne
  rw [pool_mass_eq] at mass
  have initial : Tide.Initial (live G univ).card (poolExcess G)
      (poolShortfall G) (densePool G univ).card := by
    have := pool_add G
    have := legal.low
    have := legal.minimum
    have := legal.density
    have := legal.contacts
    have five := dense_five ne
    unfold Tide.Initial
    omega
  obtain ⟨w,claim,bound⟩ := Tide.first_reach cover initial
  have paid : 3*w ≤ Flow.afterLeaves X :=
    Tide.solve_le h4 cap hc X ne le_rfl he (Tide.win_closed _) claim
  have done := sufficient paid bound
  rw [pool_add] at done
  exact done

#print axioms Erdos151.Order67.G11.TwentyFour.one_requirement
end Erdos151.Order67.G11.TwentyFour
