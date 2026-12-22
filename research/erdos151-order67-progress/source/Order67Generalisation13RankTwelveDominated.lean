import Order67Generalisation13RootExtension
import Order67Generalisation13RootUpper
import Order67ThirteenHighTwelveZeroMarksImpossible

/-! A physical rank-twelve graph yields a dominated eight-spoke root. -/
namespace Erdos151.Order67.G13
open Finset SimpleGraph
open scoped Classical

theorem rank_twelve_dominated_eight_low {G : Graph}
    (hG : G.CliqueFree 4) (hc : highCount G = 13)
    (hn : ∀ T, Safe G T → T.card ≤ 13) (ha : G.indepNum = 12) :
    ∃ (v : Fin 67) (P : Finset (Fin 67)) (F : Graph),
      P.card = 8 ∧ (∀ y ∈ P, Bare G v y ∧ bareDegree G y ≤ 5) ∧
      F.CliqueFree 4 ∧ (∀ T, Safe F T → T.card ≤ 13) ∧
      (∀ y ∈ P, Bare F v y ∧ bareDegree F y ≤ 5) ∧ Dominates F v ∧
      8 ≤ F.degree v ∧ F.degree v ≤ 13 ∧ contacts F v + 64 ≤ 12 * F.degree v := by
  classical
  let H := (univ : Finset (Fin 67)).filter (fun y => 6 ≤ bareDegree G y)
  obtain ⟨v,hv,h8⟩ := RankTwelveSupport.rank_twelve_exists_eight_spoke_high hG hc hn ha
  let P := (univ \ H).filter (Bare G v)
  have hp : P.card = 8 := h8
  have hP (y : Fin 67) (hy : y ∈ P) : Bare G v y ∧ bareDegree G y ≤ 5 := by
    obtain ⟨hl,hb⟩ := mem_filter.mp hy
    have hh := (mem_sdiff.mp hl).2
    refine ⟨hb,?_⟩
    by_contra! h
    exact hh (mem_filter.mpr ⟨mem_univ _,h⟩)
  obtain ⟨F,hF,hcap,hLow,hDom⟩ := exists_dominating_root_preserving_low hG hn hP
  have hSub : P ⊆ F.neighborFinset v := fun y hy => (F.mem_neighborFinset _ _).mpr (hLow y hy).1.1
  have hD := card_le_card hSub
  rw [hp,F.card_neighborFinset_eq_degree] at hD
  have hE : F.degree v ≤ 13 := by
    simpa using hcap (F.neighborFinset v) (Erdos151.Pack_Clique151Pivot_good_neighborhood F hF v)
  exact ⟨v,P,F,hp,hP,hF,hcap,hLow,hDom,hD,hE,contacts_upper_of_eight_low hF hcap hp hLow⟩

theorem rank_twelve_impossible_of_dominated_lower
    (hLower : ∀ (F : Graph) (v : Fin 67), F.CliqueFree 4 → (∀ T, Safe F T → T.card ≤ 13) →
      Dominates F v → 8 ≤ F.degree v → F.degree v ≤ 13 → 12 * F.degree v ≤ contacts F v + 63)
    {G : Graph} (hG : G.CliqueFree 4) (hc : highCount G = 13)
    (hn : ∀ T, Safe G T → T.card ≤ 13) (ha : G.indepNum = 12) : False := by
  obtain ⟨v,P,F,_,_,hF,hs,_,hd,h8,h13,hu⟩ := rank_twelve_dominated_eight_low hG hc hn ha
  have hl := hLower F v hF hs hd h8 h13
  omega

#print axioms rank_twelve_dominated_eight_low
#print axioms rank_twelve_impossible_of_dominated_lower
end Erdos151.Order67.G13