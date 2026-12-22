import Order67ThirteenHighDominatedRootCutoff
import Order67Generalisation13DegreeThirteenExclusion
import Order67Generalisation14OriginalColourExclusion

/-! The two lower ranks require an edge-Ramsey nonbare graph. The rank-twelve pivot has degree at most twelve. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open scoped Classical

def OriginalNoncolourable (G : SimpleGraph (Fin 67)) : Prop :=
  ¬ ∃ c : Fin 67 → Fin 67 → Bool, RootedColoring.GoodEdgeColoring (Residual.nonbareGraph G (Function.Embedding.refl _)) c

def RankTwelveSmallDominatedRootCuts (G : SimpleGraph (Fin 67)) : Prop :=
  RankTwelveRootedSurvivorCuts G ∧
    ∃ (v : Fin 67) (P : Finset (Fin 67)) (F : G13.Graph),
      P.card = 8 ∧ (∀ y ∈ P, Bare G v y ∧ bareDegree G y ≤ 5) ∧
      F.CliqueFree 4 ∧ (∀ T, Safe F T → T.card ≤ 13) ∧
      (∀ y ∈ P, Bare F v y ∧ bareDegree F y ≤ 5) ∧ G13.Dominates F v ∧
      8 ≤ F.degree v ∧ F.degree v ≤ 12 ∧ G13.contacts F v + 64 ≤ 12 * F.degree v

theorem safe_fourteen_of_thirteen_high_remaining_noncolourable
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=10 → CounterexampleOrdinaryBounds F → RankTenTightPivotCuts F → OriginalNoncolourable F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=11 → CounterexampleOrdinaryBounds F → RankElevenOrdinaryCoverageCuts F → OriginalNoncolourable F → False)
    (excludeTwelve : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=12 → CounterexampleOrdinaryBounds F → RankTwelveSmallDominatedRootCuts F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hc : highCount G≤13) : ∃ S, 14≤S.card ∧ Safe G S := by
  apply safe_fourteen_of_thirteen_high_remaining_tight_pivot ?_ ?_ ?_ hG hc
  · intro F hf hh hn ha cuts
    exact excludeTen F hf hh hn ha (original_counterexample_ordinary_bounds hf hn (by omega)) cuts
      (G14.rank_ten_eleven_original_noncolourable F hf hh hn (Or.inl ha))
  · intro F hf hh hn ha cuts
    exact excludeEleven F hf hh hn ha (original_counterexample_ordinary_bounds hf hn (by omega)) cuts
      (G14.rank_ten_eleven_original_noncolourable F hf hh hn (Or.inr ha))
  · intro F hf hh hn ha cuts
    exact excludeTwelve F hf hh hn ha (original_counterexample_ordinary_bounds hf hn (by omega))
      ⟨cuts,G13.rank_twelve_dominated_degree_at_most_twelve hf hh hn ha⟩

theorem transversal_of_thirteen_high_remaining_noncolourable
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=10 → CounterexampleOrdinaryBounds F → RankTenTightPivotCuts F → OriginalNoncolourable F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=11 → CounterexampleOrdinaryBounds F → RankElevenOrdinaryCoverageCuts F → OriginalNoncolourable F → False)
    (excludeTwelve : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=12 → CounterexampleOrdinaryBounds F → RankTwelveSmallDominatedRootCuts F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hc : highCount G≤13) : G.cliqueTransversalNumber≤53 :=
  (exists_safe_iff_transversal_le (k:=14) hG (by decide)).mp
    (safe_fourteen_of_thirteen_high_remaining_noncolourable excludeTen excludeEleven excludeTwelve hG hc)

#print axioms safe_fourteen_of_thirteen_high_remaining_noncolourable
#print axioms transversal_of_thirteen_high_remaining_noncolourable
end Erdos151.Order67