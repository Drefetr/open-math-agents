import Order67ThirteenHighElevenFourTight

/-! Every independent eleven-set has at least five highs and an explicit remaining budget. -/

namespace Erdos151.Order67
open Finset SimpleGraph
open scoped Classical

def RankElevenWidthFive (G : SimpleGraph (Fin 67)) : Prop :=
  let H := univ.filter fun x => 6≤bareDegree G x
  ∀ J : Finset (Fin 67), G.IsIndepSet J → J.card=11 → 5≤(J∩H).card ∧
    12+ElevenSlack.excess G J+ElevenSlack.loss G H J≤3*(J∩H).card

theorem rank_eleven_original_width_five {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card≤13)
    (ha : G.indepNum=11) : RankElevenWidthFive G := by
  unfold RankElevenWidthFive
  intro H J ind size
  have hH : H.card=13 := hc
  have low (z : Fin 67) (hz : z ∉ H) : bareDegree G z ≤ 5 := by
    by_contra! hh
    exact hz (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have c : ManyHigh.Context G H := ⟨hG,hn,by omega,low,fun v _ => bare_low_spokes_le_eight hG hn low v⟩
  have cut := original_six_spokes_above_eight hG hc hn (Or.inr ha)
  have b := ElevenSlack.maximum_budget c hH ha cut ind size
  refine ⟨?_,b⟩
  by_contra! small
  exact ElevenSlack.tight_four c hH ha cut ind size (by omega)

#print axioms rank_eleven_original_width_five
end Erdos151.Order67
