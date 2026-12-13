import Order67ThirteenHighElevenWidthFive
import Order67ThirteenHighTenExteriorNine

namespace Erdos151.Order67
open Finset SimpleGraph RankTenJoint
open scoped Classical

def RankTenExteriorNine (G : SimpleGraph (Fin 67)) : Prop :=
  let H := univ.filter fun z => 6≤bareDegree G z
  ∀ x, bareDegree G x=10 → bareContacts G H x=8 →
    let P := H.filter (Bare G x)
    (∑ y∈P,(bareDegree G y-5))≤25 ∧ bareHighExcess G H (ManyHigh.bareRow G x)≤9

theorem safe_fourteen_of_thirteen_high_remaining_width
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=10 → CounterexampleOrdinaryBounds F → RankTenTightPivotCuts F → RankTenExteriorCuts F → OriginalLowCore F → CriticalContactCuts F → SaturatedContactCuts F → SixSpokesAboveEight F → RankTenExteriorNine F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=11 → CounterexampleOrdinaryBounds F → RankElevenOrdinaryCoverageCuts F → OriginalLowCore F → CriticalContactCuts F → SaturatedContactCuts F → SixSpokesAboveEight F → RankElevenWidthFive F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hc : highCount G≤13) : ∃ S, 14≤S.card ∧ Safe G S := by
  exact safe_fourteen_of_thirteen_high_remaining_six_spoke
    (fun F hf hh hn ha b c e q t sat six => excludeTen F hf hh hn ha b c e q t sat six
      (rank_ten_original_eight_exterior_nine hf hh hn ha))
    (fun F hf hh hn ha b c q t sat six => excludeEleven F hf hh hn ha b c q t sat six
      (rank_eleven_original_width_five hf hh hn ha)) hG hc


theorem transversal_of_thirteen_high_remaining_width
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=10 → CounterexampleOrdinaryBounds F → RankTenTightPivotCuts F → RankTenExteriorCuts F → OriginalLowCore F → CriticalContactCuts F → SaturatedContactCuts F → SixSpokesAboveEight F → RankTenExteriorNine F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=11 → CounterexampleOrdinaryBounds F → RankElevenOrdinaryCoverageCuts F → OriginalLowCore F → CriticalContactCuts F → SaturatedContactCuts F → SixSpokesAboveEight F → RankElevenWidthFive F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hc : highCount G≤13) : G.cliqueTransversalNumber≤53 :=
  (exists_safe_iff_transversal_le (k:=14) hG (by decide)).mp
    (safe_fourteen_of_thirteen_high_remaining_width excludeTen excludeEleven hG hc)

#print axioms safe_fourteen_of_thirteen_high_remaining_width
#print axioms transversal_of_thirteen_high_remaining_width
end Erdos151.Order67
