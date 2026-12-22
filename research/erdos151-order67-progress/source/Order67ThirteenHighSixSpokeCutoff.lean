import Order67ThirteenHighSaturatedCutoff
import Order67Generalisation13SwapOriginal

/-! In both surviving ranks a vertex of bare degree nine or higher has at most six low spokes. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open scoped Classical

def SixSpokesAboveEight (G : SimpleGraph (Fin 67)) : Prop :=
  ∀ v, 9≤bareDegree G v → (univ.filter fun y => Bare G v y ∧ bareDegree G y≤5).card≤6

theorem original_six_spokes_above_eight {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card≤13)
    (ha : G.indepNum=10 ∨ G.indepNum=11) : SixSpokesAboveEight G := by
  intro v hv
  by_contra! many
  have bound := G13.original_spokes_and_marks hG hc hn ha v (by omega)
  exact G13.Swap.original_nine_seven_impossible hG hc hn ha v (by omega) many

theorem safe_fourteen_of_thirteen_high_remaining_six_spoke
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=10 → CounterexampleOrdinaryBounds F → RankTenTightPivotCuts F → RankTenExteriorCuts F → OriginalLowCore F → CriticalContactCuts F → SaturatedContactCuts F → SixSpokesAboveEight F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=11 → CounterexampleOrdinaryBounds F → RankElevenOrdinaryCoverageCuts F → OriginalLowCore F → CriticalContactCuts F → SaturatedContactCuts F → SixSpokesAboveEight F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hc : highCount G≤13) : ∃ S, 14≤S.card ∧ Safe G S := by
  exact safe_fourteen_of_thirteen_high_remaining_saturated
    (fun F hf hh hn ha b c e q t sat => excludeTen F hf hh hn ha b c e q t sat
      (original_six_spokes_above_eight hf hh hn (Or.inl ha)))
    (fun F hf hh hn ha b c q t sat => excludeEleven F hf hh hn ha b c q t sat
      (original_six_spokes_above_eight hf hh hn (Or.inr ha))) hG hc

#print axioms original_six_spokes_above_eight

theorem transversal_of_thirteen_high_remaining_six_spoke
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=10 → CounterexampleOrdinaryBounds F → RankTenTightPivotCuts F → RankTenExteriorCuts F → OriginalLowCore F → CriticalContactCuts F → SaturatedContactCuts F → SixSpokesAboveEight F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=11 → CounterexampleOrdinaryBounds F → RankElevenOrdinaryCoverageCuts F → OriginalLowCore F → CriticalContactCuts F → SaturatedContactCuts F → SixSpokesAboveEight F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hc : highCount G≤13) : G.cliqueTransversalNumber≤53 :=
  (exists_safe_iff_transversal_le (k:=14) hG (by decide)).mp
    (safe_fourteen_of_thirteen_high_remaining_six_spoke excludeTen excludeEleven hG hc)

#print axioms safe_fourteen_of_thirteen_high_remaining_six_spoke
#print axioms transversal_of_thirteen_high_remaining_six_spoke
end Erdos151.Order67
