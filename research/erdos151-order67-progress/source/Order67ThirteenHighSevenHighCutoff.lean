import Order67ThirteenHighExchangeCutoff
import Order67ThirteenHighTenSevenHigh

/-! Reduction after excluding every eight-high grade-ten pivot at rank ten. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open scoped Classical

def RankTenSevenHigh (G : SimpleGraph (Fin 67)) : Prop :=
  let H := (univ : Finset (Fin 67)).filter fun z => 6≤bareDegree G z
  ∀ x, bareDegree G x=10 → bareContacts G H x≤7

theorem safe_fourteen_of_thirteen_high_remaining_seven_high
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=10 → CounterexampleOrdinaryBounds F → RankTenTightPivotCuts F → RankTenExteriorCuts F → OriginalLowCore F → CriticalContactCuts F → SaturatedContactCuts F → SixSpokesAboveEight F → RankTenExteriorNine F → RankTenEightBudget F → RankTenExchange F → RankTenSevenHigh F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=11 → CounterexampleOrdinaryBounds F → RankElevenOrdinaryCoverageCuts F → OriginalLowCore F → CriticalContactCuts F → SaturatedContactCuts F → SixSpokesAboveEight F → RankElevenWidthFive F → RankElevenRetention F → RankElevenNoTen F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hc : highCount G≤13) : ∃ S, 14≤S.card ∧ Safe G S := by
  exact safe_fourteen_of_thirteen_high_remaining_exchange
    (fun F hf hh hn ha b c e q t sat six old current ex => excludeTen F hf hh hn ha b c e q t sat six old current ex
      (TenSlack.rank_ten_original_grade_ten_high_contacts_le_seven hf hh hn ha))
    excludeEleven hG hc


theorem transversal_of_thirteen_high_remaining_seven_high
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=10 → CounterexampleOrdinaryBounds F → RankTenTightPivotCuts F → RankTenExteriorCuts F → OriginalLowCore F → CriticalContactCuts F → SaturatedContactCuts F → SixSpokesAboveEight F → RankTenExteriorNine F → RankTenEightBudget F → RankTenExchange F → RankTenSevenHigh F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=11 → CounterexampleOrdinaryBounds F → RankElevenOrdinaryCoverageCuts F → OriginalLowCore F → CriticalContactCuts F → SaturatedContactCuts F → SixSpokesAboveEight F → RankElevenWidthFive F → RankElevenRetention F → RankElevenNoTen F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hc : highCount G≤13) : G.cliqueTransversalNumber≤53 :=
  (exists_safe_iff_transversal_le (k:=14) hG (by decide)).mp
    (safe_fourteen_of_thirteen_high_remaining_seven_high excludeTen excludeEleven hG hc)

#print axioms safe_fourteen_of_thirteen_high_remaining_seven_high
#print axioms transversal_of_thirteen_high_remaining_seven_high
end Erdos151.Order67
