import Order67Generalisation13RankTwelveDominated
import Order67Generalisation13DominatingRootLowerLuna

/-! Eliminate root degree thirteen in the original eight-low-spoke problem. -/
namespace Erdos151.Order67.G13
open Finset SimpleGraph
open scoped Classical

theorem outside_card (G : Graph) (v : Fin 67) : (outside G v).card=66-G.degree v := by
  have h : outside G v = Gᶜ.neighborFinset v := by
    ext x
    simp [outside,compl_adj,ne_comm]
  rw [h,Gᶜ.card_neighborFinset_eq_degree,G.degree_compl,Fintype.card_fin]

theorem degree_thirteen_dominates {G : Graph} {v : Fin 67} (hG : G.CliqueFree 4)
    (hc : ∀ T, Safe G T → T.card ≤ 13) (hd : G.degree v=13) : Dominates G v := by
  by_contra hm
  obtain ⟨F,hF,hNo,_,hInc⟩ := extend_root_preserving_low (P:=∅) hG hc (by simp) hm
  have hbound : F.degree v ≤ 13 := by
    simpa using hNo (F.neighborFinset v) (Erdos151.Pack_Clique151Pivot_good_neighborhood F hF v)
  omega

theorem degree_thirteen_eight_low_impossible {G : Graph} {v : Fin 67} {P : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hc : ∀ T, Safe G T → T.card ≤ 13)
    (hd : G.degree v=13) (hp : P.card=8) (hP : ∀ y∈P, Bare G v y ∧ bareDegree G y≤5) : False := by
  have hN : (G.neighborFinset v).card=13 := (G.card_neighborFinset_eq_degree v).trans hd
  have hX : (outside G v).card=53 := by rw [outside_card,hd]
  have hL := degree_thirteen_dominating_contacts_lower G v (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG v)
    hc (degree_thirteen_dominates hG hc hd) hN hX
  have hU := contacts_upper_of_eight_low hG hc hp hP
  omega

theorem rank_twelve_dominated_degree_at_most_twelve {G : Graph}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card≤13) (ha : G.indepNum=12) :
    ∃ (v : Fin 67) (P : Finset (Fin 67)) (F : Graph),
      P.card = 8 ∧ (∀ y∈P, Bare G v y ∧ bareDegree G y≤5) ∧
      F.CliqueFree 4 ∧ (∀ T, Safe F T → T.card≤13) ∧
      (∀ y∈P, Bare F v y ∧ bareDegree F y≤5) ∧ Dominates F v ∧
      8≤F.degree v ∧ F.degree v≤12 ∧ contacts F v + 64 ≤ 12*F.degree v := by
  obtain ⟨v,P,F,hp,hP,hF,hs,hL,hD,h8,h13,hu⟩ := rank_twelve_dominated_eight_low hG hc hn ha
  have hne : F.degree v≠13 := fun he => degree_thirteen_eight_low_impossible hF hs he hp hL
  exact ⟨v,P,F,hp,hP,hF,hs,hL,hD,h8,by omega,hu⟩

#print axioms outside_card
#print axioms degree_thirteen_dominates
#print axioms degree_thirteen_eight_low_impossible
#print axioms rank_twelve_dominated_degree_at_most_twelve
end Erdos151.Order67.G13