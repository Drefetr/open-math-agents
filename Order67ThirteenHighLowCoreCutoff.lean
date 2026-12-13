import Order67ThirteenHighNoncolourableCutoff
import Order67ThirteenHighTwelveSuppliedDrop108Impossible
import Order67Generalisation14AllRankCore

/-! Lower-rank counterexamples require a large marked core on original low vertices. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open scoped Classical

def OriginalLowCore (G : SimpleGraph (Fin 67)) : Prop :=
  ∃ Q : SimpleGraph (Fin 67), Q≤Residual.nonbareGraph G (Function.Embedding.refl _) ∧ Q.CliqueFree 4 ∧
    G14.NoGoodColour Q ∧ 14≤(G11Core.active Q).card ∧ 57≤Q.edgeFinset.card ∧
    (∀ v∈G11Core.active Q, 8≤Q.degree v ∧ bareDegree G v≤5) ∧
    ∃ v∈G11Core.active Q, 9≤Q.degree v ∧ bareDegree G v≤4

def ExcludesSupplied108 (G : SimpleGraph (Fin 67)) : Prop :=
  ¬RankTwelveProfile.Realizes G (univ.filter fun z => 6≤bareDegree G z) (RankTwelveProfile.suppliedProfiles[108]?.getD default)

theorem safe_fourteen_of_thirteen_high_remaining_low_core
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=10 → CounterexampleOrdinaryBounds F → RankTenTightPivotCuts F → OriginalLowCore F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=11 → CounterexampleOrdinaryBounds F → RankElevenOrdinaryCoverageCuts F → OriginalLowCore F → False)
    (excludeTwelve : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=12 → CounterexampleOrdinaryBounds F → RankTwelveSmallDominatedRootCuts F → ExcludesSupplied108 F → OriginalLowCore F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hc : highCount G≤13) : ∃ S, 14≤S.card ∧ Safe G S := by
  apply safe_fourteen_of_thirteen_high_remaining_noncolourable ?_ ?_ ?_ hG hc
  · intro F hf hh hn ha bounds cuts _
    exact excludeTen F hf hh hn ha bounds cuts (G14.rank_ten_eleven_original_marked_core_size F hf hh hn (Or.inl ha))
  · intro F hf hh hn ha bounds cuts _
    exact excludeEleven F hf hh hn ha bounds cuts (G14.rank_ten_eleven_original_marked_core_size F hf hh hn (Or.inr ha))
  · intro F hf hh hn ha bounds cuts
    exact excludeTwelve F hf hh hn ha bounds cuts (RankTwelveProfile.rank_twelve_original_supplied_108_impossible hf hh hn ha)
      (G14.original_counterexample_large_marked_core F hf hh.le hn)

theorem transversal_of_thirteen_high_remaining_low_core
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=10 → CounterexampleOrdinaryBounds F → RankTenTightPivotCuts F → OriginalLowCore F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=11 → CounterexampleOrdinaryBounds F → RankElevenOrdinaryCoverageCuts F → OriginalLowCore F → False)
    (excludeTwelve : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=12 → CounterexampleOrdinaryBounds F → RankTwelveSmallDominatedRootCuts F → ExcludesSupplied108 F → OriginalLowCore F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hc : highCount G≤13) : G.cliqueTransversalNumber≤53 :=
  (exists_safe_iff_transversal_le (k:=14) hG (by decide)).mp
    (safe_fourteen_of_thirteen_high_remaining_low_core excludeTen excludeEleven excludeTwelve hG hc)

#print axioms safe_fourteen_of_thirteen_high_remaining_low_core
#print axioms transversal_of_thirteen_high_remaining_low_core
end Erdos151.Order67