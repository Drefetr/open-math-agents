import Order67ThirteenHighRetentionCutoff
import Order67ThirteenHighTenExteriorTwentyThree
import Order67ThirteenHighElevenNoTenSeven

/-! The two-rank reduction with the exchange bound and the no-ten missed clique. -/
namespace Erdos151.Order67
open Finset SimpleGraph RankTenJoint
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open scoped Classical

def RankTenExchange (G : SimpleGraph (Fin 67)) : Prop :=
    let H := (univ : Finset (Fin 67)).filter fun z => 6≤bareDegree G z
    ∀ x, bareDegree G x=10 → bareContacts G H x=8 →
    let P := H.filter (Bare G x)
    let d := bareContacts G H
    let J := bareRow G x
    let E := bareHighExcess G H J
    let B := ∑ y∈P,(bareDegree G y-5)
    B≤23 ∧ E≤8 ∧ (∑ y∈P,d y)≤18 ∧
      15+E+(∑ y∈J \ H,(5-bareDegree G y))≤B ∧
      (E=8 → B=23 ∧ (∀ y∈J \ H,bareDegree G y=5) ∧
        (∑ y∈univ \ J,(bareContacts G J y-2))=10)

def RankElevenNoTen (G : SimpleGraph (Fin 67)) : Prop :=
  let H := univ.filter fun z => 6≤bareDegree G z
  (∀ z∈H, bareDegree G z≤9) → ∀ x∈H,
    (∀ J : Finset (Fin 67), G.IsIndepSet J → J.card=10 → bareContacts G (J \ H) x≤5) ∧
    (∀ J : Finset (Fin 67), G.IsIndepSet J → J.card=9 → bareContacts G (J \ H) x≤6) ∧
    (∀ S D : Finset (Fin 67), S.card=7 → (∀ v∈S, Bare G x v ∧ v∉H) → Disjoint S D →
      (∀ v∈S, ∀ z∈D, ¬G.Adj v z) → G.IsClique D ∧ D.card≤3)

theorem rank_eleven_original_no_ten {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card≤13)
    (ha : G.indepNum=11) : RankElevenNoTen G := by
  unfold RankElevenNoTen
  intro H top x hx
  have hH : H.card=13 := hc
  have low (z : Fin 67) (hz : z ∉ H) : bareDegree G z ≤ 5 := by
    by_contra! hh
    exact hz (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have c : ManyHigh.Context G H := ⟨hG,hn,by omega,low,fun v _ => bare_low_spokes_le_eight hG hn low v⟩
  have cut := original_six_spokes_above_eight hG hc hn (Or.inr ha)
  exact ⟨fun _ ind n => ElevenSlack.no_ten_six_retained c hH ha cut top ind n hx,
    fun _ ind n => ElevenSlack.no_ten_nine_seven c hH ha cut top ind n hx,
    fun _ _ => ElevenSlack.no_ten_seven_missed c hH ha cut top hx⟩

#print axioms rank_eleven_original_no_ten

theorem safe_fourteen_of_thirteen_high_remaining_exchange
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=10 → CounterexampleOrdinaryBounds F → RankTenTightPivotCuts F → RankTenExteriorCuts F → OriginalLowCore F → CriticalContactCuts F → SaturatedContactCuts F → SixSpokesAboveEight F → RankTenExteriorNine F → RankTenEightBudget F → RankTenExchange F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=11 → CounterexampleOrdinaryBounds F → RankElevenOrdinaryCoverageCuts F → OriginalLowCore F → CriticalContactCuts F → SaturatedContactCuts F → SixSpokesAboveEight F → RankElevenWidthFive F → RankElevenRetention F → RankElevenNoTen F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hc : highCount G≤13) : ∃ S, 14≤S.card ∧ Safe G S := by
  exact safe_fourteen_of_thirteen_high_remaining_retention
    (fun F hf hh hn ha b c e q t sat six old current => excludeTen F hf hh hn ha b c e q t sat six old current
      (rank_ten_original_eight_twenty_three hf hh hn ha))
    (fun F hf hh hn ha b c q t sat six old current => excludeEleven F hf hh hn ha b c q t sat six old current
      (rank_eleven_original_no_ten hf hh hn ha)) hG hc


theorem transversal_of_thirteen_high_remaining_exchange
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=10 → CounterexampleOrdinaryBounds F → RankTenTightPivotCuts F → RankTenExteriorCuts F → OriginalLowCore F → CriticalContactCuts F → SaturatedContactCuts F → SixSpokesAboveEight F → RankTenExteriorNine F → RankTenEightBudget F → RankTenExchange F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=11 → CounterexampleOrdinaryBounds F → RankElevenOrdinaryCoverageCuts F → OriginalLowCore F → CriticalContactCuts F → SaturatedContactCuts F → SixSpokesAboveEight F → RankElevenWidthFive F → RankElevenRetention F → RankElevenNoTen F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hc : highCount G≤13) : G.cliqueTransversalNumber≤53 :=
  (exists_safe_iff_transversal_le (k:=14) hG (by decide)).mp
    (safe_fourteen_of_thirteen_high_remaining_exchange excludeTen excludeEleven hG hc)

#print axioms safe_fourteen_of_thirteen_high_remaining_exchange
#print axioms transversal_of_thirteen_high_remaining_exchange
end Erdos151.Order67
