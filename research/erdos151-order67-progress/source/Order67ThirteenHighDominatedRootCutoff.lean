import Order67Generalisation13RankTwelveDominated
import Order67Generalisation10OriginalGraphBounds
import Order67SmallResidualAtlasAll
import Order67ThirteenHighTightPivotCutoff

/-! Physical edge and missed-set bounds at all three remaining ranks. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open scoped Classical

def CounterexampleOrdinaryBounds (G : SimpleGraph (Fin 67)) : Prop :=
  300 ≤ G.edgeFinset.card ∧
  ∀ S D : Finset (Fin 67), G.IsIndepSet S → Disjoint S D →
    (∀ v ∈ S, ∀ z ∈ D, ¬ G.Adj v z) →
    (S.card=5 → D.card≤37) ∧ (S.card=6 → D.card≤28) ∧ (S.card=7 → D.card≤21) ∧
    (S.card=8 → D.card≤14) ∧ (S.card=9 → D.card≤9) ∧ (S.card=10 → D.card≤6)

theorem original_counterexample_ordinary_bounds {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : ∀ T, Safe G T → T.card ≤ 13) (ha : G.indepNum ≤ 12) :
    CounterexampleOrdinaryBounds G :=
  ⟨Scalar.order_sixty_seven_edges_at_least_three_hundred G hG hc,
   fun _ _ hi hd hx => rank_twelve_original_ordinary_missed_bounds hG ha hc hi hd hx⟩

def RankTwelveDominatedRootCuts (G : SimpleGraph (Fin 67)) : Prop :=
  RankTwelveRootedSurvivorCuts G ∧
    ∃ (v : Fin 67) (P : Finset (Fin 67)) (F : G13.Graph),
      P.card = 8 ∧ (∀ y ∈ P, Bare G v y ∧ bareDegree G y ≤ 5) ∧
      F.CliqueFree 4 ∧ (∀ T, Safe F T → T.card ≤ 13) ∧
      (∀ y ∈ P, Bare F v y ∧ bareDegree F y ≤ 5) ∧ G13.Dominates F v ∧
      8 ≤ F.degree v ∧ F.degree v ≤ 13 ∧ G13.contacts F v + 64 ≤ 12 * F.degree v

theorem safe_fourteen_of_thirteen_high_remaining_dominated_root
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=10 → CounterexampleOrdinaryBounds F → RankTenTightPivotCuts F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=11 → CounterexampleOrdinaryBounds F → RankElevenOrdinaryCoverageCuts F → False)
    (excludeTwelve : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=12 → CounterexampleOrdinaryBounds F → RankTwelveDominatedRootCuts F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hc : highCount G≤13) : ∃ S, 14≤S.card ∧ Safe G S := by
  apply safe_fourteen_of_thirteen_high_remaining_tight_pivot ?_ ?_ ?_ hG hc
  · intro F hf hh hn ha cuts
    exact excludeTen F hf hh hn ha (original_counterexample_ordinary_bounds hf hn (by omega)) cuts
  · intro F hf hh hn ha cuts
    exact excludeEleven F hf hh hn ha (original_counterexample_ordinary_bounds hf hn (by omega)) cuts
  · intro F hf hh hn ha cuts
    exact excludeTwelve F hf hh hn ha (original_counterexample_ordinary_bounds hf hn (by omega))
      ⟨cuts,G13.rank_twelve_dominated_eight_low hf hh hn ha⟩

theorem transversal_of_thirteen_high_remaining_dominated_root
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=10 → CounterexampleOrdinaryBounds F → RankTenTightPivotCuts F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=11 → CounterexampleOrdinaryBounds F → RankElevenOrdinaryCoverageCuts F → False)
    (excludeTwelve : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=12 → CounterexampleOrdinaryBounds F → RankTwelveDominatedRootCuts F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hc : highCount G≤13) : G.cliqueTransversalNumber≤53 :=
  (exists_safe_iff_transversal_le (k:=14) hG (by decide)).mp
    (safe_fourteen_of_thirteen_high_remaining_dominated_root excludeTen excludeEleven excludeTwelve hG hc)

#print axioms original_counterexample_ordinary_bounds
#print axioms safe_fourteen_of_thirteen_high_remaining_dominated_root
#print axioms transversal_of_thirteen_high_remaining_dominated_root
end Erdos151.Order67