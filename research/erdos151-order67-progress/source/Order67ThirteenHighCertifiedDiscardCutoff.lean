import Order67ThirteenHighMarkedDiscardCutoff
import Order67ThirteenHighElevenFiniteRootedRowCuts
import Order67ThirteenHighTwelveDiscard122Original
import Order67ThirteenHighTwelveDiscard122RefinementsOriginal
import Order67ThirteenHighOrdinaryWidthCoverage
import Order67ElevenRankOrdinaryMissedBounds

/-! A cutoff reduction consuming the marked discard family and distinct ordinary coverage bounds. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open scoped Classical

def RankTenOrdinaryCoverageCuts (G : SimpleGraph (Fin 67)) : Prop :=
  RankTenExactColumnCuts G ∧
    let H := (univ : Finset (Fin 67)).filter fun v => 6≤bareDegree G v
    ∀ x, bareContacts G H x=8 →
      let P := H.filter (Bare G x)
      let D := (univ \ P).filter fun z => ∀ v ∈ P, ¬G.Adj v z
      let hits := (univ \ H).filter fun z => ∃ v ∈ P, G.Adj v z
      D.card≤8 ∧ 46+(D ∩ H).card≤hits.card

def RankElevenOrdinaryCoverageCuts (G : SimpleGraph (Fin 67)) : Prop :=
  RankElevenFiniteRootedRowCuts G ∧ ∀ (S D : Finset (Fin 67)), G.IsIndepSet S →
    Disjoint S D → (∀ v ∈ S, ∀ z ∈ D, ¬G.Adj v z) →
    (S.card=5 → D.card≤35) ∧ (S.card=6 → D.card≤26) ∧ (S.card=7 → D.card≤19) ∧
      (S.card=8 → D.card≤12) ∧ (S.card=9 → D.card≤7)

def RankTwelveCertifiedDiscardCuts (G : SimpleGraph (Fin 67)) : Prop :=
  RankTwelveMarkedDiscardCuts G ∧
    let H := (univ : Finset (Fin 67)).filter fun v => 6≤bareDegree G v
    ∀ k ∈ ([122,123,124] : List Nat), ¬RankTwelveProfile.Realizes G H (RankTwelveProfile.suppliedProfiles[k]?.getD default)

theorem rank_twelve_original_certified_discard_cuts {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card≤13)
    (ha : G.indepNum=12) : RankTwelveCertifiedDiscardCuts G := by
  refine ⟨rank_twelve_original_marked_discard_cuts hG hc hn ha,?_⟩
  dsimp only
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl
  · exact RankTwelveProfile.original_supplied_discard_122_impossible hG hc hn ha
  · exact RankTwelveProfile.original_supplied_123_via_122_impossible hG hc hn ha
  · exact RankTwelveProfile.original_supplied_124_via_122_impossible hG hc hn ha

theorem safe_fourteen_of_thirteen_high_remaining_certified_discard
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=10 → RankTenOrdinaryCoverageCuts F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=11 → RankElevenOrdinaryCoverageCuts F → False)
    (excludeTwelve : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=12 → RankTwelveCertifiedDiscardCuts F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hc : highCount G≤13) : ∃ S, 14≤S.card ∧ Safe G S := by
  apply safe_fourteen_of_thirteen_high_remaining_marked_discard ?_ ?_ ?_ hG hc
  · intro F hf hc hn ha cuts
    exact excludeTen F hf hc hn ha ⟨cuts,fun x => rank_ten_original_eight_high_pivot_ordinary_coverage hf hc ha x⟩
  · intro F hf hc hn ha _
    exact excludeEleven F hf hc hn ha ⟨rank_eleven_original_finite_rooted_row_cuts hf hc hn ha,
      fun _ _ hi hd hx => rank_eleven_original_ordinary_missed_bounds hf ha.le hn hi hd hx⟩
  · intro F hf hc hn ha _
    exact excludeTwelve F hf hc hn ha (rank_twelve_original_certified_discard_cuts hf hc hn ha)

theorem transversal_of_thirteen_high_remaining_certified_discard
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=10 → RankTenOrdinaryCoverageCuts F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=11 → RankElevenOrdinaryCoverageCuts F → False)
    (excludeTwelve : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=12 → RankTwelveCertifiedDiscardCuts F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hc : highCount G≤13) : G.cliqueTransversalNumber≤53 :=
  (exists_safe_iff_transversal_le (k:=14) hG (by decide)).mp
    (safe_fourteen_of_thirteen_high_remaining_certified_discard excludeTen excludeEleven excludeTwelve hG hc)

#print axioms rank_twelve_original_certified_discard_cuts
#print axioms safe_fourteen_of_thirteen_high_remaining_certified_discard
#print axioms transversal_of_thirteen_high_remaining_certified_discard
end Erdos151.Order67
