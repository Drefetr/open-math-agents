import Order67ThirteenHighTenExteriorBudgetOriginal
import Order67ThirteenHighLowCoreCutoff
import Order67Generalisation13RankTwelveExcluded

/-! Rank twelve is impossible. Both remaining ranks require a large original low core. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open scoped Classical

def RankTenExteriorCuts (G : SimpleGraph (Fin 67)) : Prop :=
  let H := (univ : Finset (Fin 67)).filter fun z => 6≤bareDegree G z
  ∀ x, bareDegree G x=10 → bareContacts G H x=8 →
    (∑ y∈H.filter (Bare G x),(bareDegree G y-5))≤25 ∧
      RankTenJoint.bareHighExcess G H (ManyHigh.bareRow G x)≤10

theorem safe_fourteen_of_thirteen_high_remaining_two_ranks
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=10 → CounterexampleOrdinaryBounds F → RankTenTightPivotCuts F → RankTenExteriorCuts F → OriginalLowCore F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=11 → CounterexampleOrdinaryBounds F → RankElevenOrdinaryCoverageCuts F → OriginalLowCore F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hc : highCount G≤13) : ∃ S, 14≤S.card ∧ Safe G S := by
  exact safe_fourteen_of_thirteen_high_remaining_low_core
    (fun F hf hh hn ha bounds cuts => excludeTen F hf hh hn ha bounds cuts
      (RankTenJoint.rank_ten_original_eight_exterior_budget hf hh hn ha)) excludeEleven
    (fun _ hf hh hn ha _ _ _ _ => G13.rank_twelve_original_impossible hf hh hn ha) hG hc

theorem transversal_of_thirteen_high_remaining_two_ranks
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=10 → CounterexampleOrdinaryBounds F → RankTenTightPivotCuts F → RankTenExteriorCuts F → OriginalLowCore F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=11 → CounterexampleOrdinaryBounds F → RankElevenOrdinaryCoverageCuts F → OriginalLowCore F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hc : highCount G≤13) : G.cliqueTransversalNumber≤53 :=
  (exists_safe_iff_transversal_le (k:=14) hG (by decide)).mp
    (safe_fourteen_of_thirteen_high_remaining_two_ranks excludeTen excludeEleven hG hc)

#print axioms safe_fourteen_of_thirteen_high_remaining_two_ranks
#print axioms transversal_of_thirteen_high_remaining_two_ranks
end Erdos151.Order67
