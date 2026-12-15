import Order67G11TwentyThreePhysical
import Order67G11FlowStart

/-! Apply the checked deletion choices to the initial population. Each
alternative uses the same original excess bound, live set and retained
sets as the physical score comparison. -/
namespace Erdos151.Order67.G11.TwentyThree
open Finset SimpleGraph Generalisation12.Luna G11Core
open scoped Classical

private theorem sufficient {t E D u w M : Nat} (paid : 3*w ≤ M)
    (bound : 32778 ≤ 25*w+14*(t+E)+9*E+12*u+19*D ∨
      29181 ≤ 22*w+17*(t+E)+12*E+17*u+12*D ∨
      30837 ≤ 23*w+14*(t+E)+24*E+25*u+13*D) :
    reqA.target ≤ reqA.evaluate M (t+E) E u D ∨
    reqC.target ≤ reqC.evaluate M (t+E) E u D ∨
    reqD.target ≤ reqD.evaluate M (t+E) E u D ∨
    reqE.target ≤ reqE.evaluate M (t+E) E u D := by
  simp only [Requirement.evaluate,reqA,reqC,reqD,reqE]
  omega

private theorem large_energy {T : Nat} (h : 78 ≤ T) (M E u D : Nat) :
    reqE.target ≤ reqE.evaluate M T E u D := by
  simp only [reqE,Requirement.evaluate,Nat.zero_mul,Nat.zero_add,Nat.add_zero]
  omega

theorem one_requirement (cover : Flow.firstStart.Covers)
    (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (h4 : G.CliqueFree 4) (cap : ∀ S, Erdos151.Order67.Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 23) :
    (live G univ).Nonempty ∧
      (Satisfied G X reqA ∨ Satisfied G X reqC ∨ Satisfied G X reqD ∨ Satisfied G X reqE) := by
  have hd (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
  obtain ⟨Q,c⟩ := exists_critical G h4 (marked_noncolourable G h4 cap hc)
  obtain ⟨v,hv,_⟩ := c.large
  have ne : (live G univ).Nonempty := ⟨v,c.live (subset_univ _) hv⟩
  refine ⟨ne,?_⟩
  by_cases big : 78 ≤ poolEnergy G
  · exact .inr (.inr (.inr (large_energy big _ _ _ _)))
  have he : poolEnergy G ≤ 91 := by omega
  have pop := Flow.population hd hc
  have legal := Flow.initial hd le_rfl ne pop he
  have upper := excess_le_pool G
  have dense := Flow.excess_cap hd
  have active := card_le_card (show densePool G univ ⊆ live G univ from sdiff_subset)
  obtain ⟨_,mass,ed,_,dt⟩ := pool_caps G hd ne
  rw [pool_mass_eq] at mass
  have initial : Flow.Initial (live G univ).card (poolExcess G)
      (poolShortfall G) (densePool G univ).card := by
    have := pool_add G
    have := legal.low
    have := legal.minimum
    have := legal.density
    have := legal.contacts
    unfold Flow.Initial
    omega
  obtain ⟨w,claim,bound⟩ := Flow.first_reach cover initial
  have paid := Flow.solve_le h4 cap hc X ne le_rfl he (Flow.win_closed _) claim
  have done := sufficient paid bound
  rw [pool_add] at done
  exact done

#print axioms one_requirement
end Erdos151.Order67.G11.TwentyThree
