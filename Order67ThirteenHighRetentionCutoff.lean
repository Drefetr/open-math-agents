import Order67ThirteenHighWidthCutoff
import Order67ThirteenHighTenExteriorTwentyFour
import Order67ThirteenHighElevenSevenCompanion
import Order67ThirteenHighElevenSevenMarks
import Order67ThirteenHighElevenNineSixPureCutLuna

/-! The two remaining rank contradictions with the sharp eight-high budget and low-spoke restrictions. -/
namespace Erdos151.Order67
open Finset SimpleGraph RankTenJoint
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open scoped Classical

def RankTenEightBudget (G : SimpleGraph (Fin 67)) : Prop :=
    let H := (univ : Finset (Fin 67)).filter fun z => 6≤bareDegree G z
    ∀ x, bareDegree G x=10 → bareContacts G H x=8 →
    let P := H.filter (Bare G x)
    let d := bareContacts G H
    let J := bareRow G x
    let E := bareHighExcess G H J
    let B := ∑ y∈P,(bareDegree G y-5)
    B≤24 ∧ E≤9 ∧ (∑ y∈P,d y)≤19 ∧
      15+E+(∑ y∈J \ H,(5-bareDegree G y))≤B ∧
      (E=9 → B=24 ∧ (∀ y∈J \ H,bareDegree G y=5) ∧
        (∑ y∈univ \ J,(bareContacts G J y-2))=11)

def RankElevenRetention (G : SimpleGraph (Fin 67)) : Prop :=
  let H := univ.filter fun z => 6≤bareDegree G z
  ∀ x∈H,
    (bareDegree G x=9 → spokes G H x=6 → PureAt G x) ∧
    (bareDegree G x=8 → spokes G H x=7 → G.degree x≤10 ∧
      ∀ y, G.Adj x y → ¬Bare G x y → y∈H) ∧
    (∀ J : Finset (Fin 67), G.IsIndepSet J → J.card=10 →
      bareContacts G (J \ H) x≤6 ∧ (6≤bareContacts G (J \ H) x → OrdinaryLocal G J)) ∧
    (∀ J : Finset (Fin 67), G.IsIndepSet J → J.card=11 → bareContacts G (J \ H) x≤4) ∧
    (∀ S D : Finset (Fin 67), S.card=7 → (∀ v∈S, Bare G x v ∧ v∉H) → Disjoint S D →
      (∀ v∈S, ∀ z∈D, ¬G.Adj v z) → D.card≤8)

theorem rank_eleven_original_retention {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card≤13)
    (ha : G.indepNum=11) : RankElevenRetention G := by
  unfold RankElevenRetention
  intro H x hx
  have hH : H.card=13 := hc
  have low (z : Fin 67) (hz : z ∉ H) : bareDegree G z ≤ 5 := by
    by_contra! hh
    exact hz (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have c : ManyHigh.Context G H := ⟨hG,hn,by omega,low,fun v _ => bare_low_spokes_le_eight hG hn low v⟩
  have cut := original_six_spokes_above_eight hG hc hn (Or.inr ha)
  exact ⟨rank_eleven_grade_nine_six_spoke_pure_of_cut c hH ha cut hx,
    fun g sp => ⟨ElevenSlack.seven_grade_eight_degree c hH ha cut hx g sp,
      fun _ => ElevenSlack.seven_marked_high c hH ha cut hx g sp⟩,
    fun _ ind n => ElevenSlack.ten_low_cap c hH ha cut ind n hx,
    fun _ ind n => ElevenSlack.eleven_low_cap c hH ha cut ind n hx,
    fun _ _ => ElevenSlack.seven_missed c hH ha cut hx⟩

#print axioms rank_eleven_original_retention

theorem safe_fourteen_of_thirteen_high_remaining_retention
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=10 → CounterexampleOrdinaryBounds F → RankTenTightPivotCuts F → RankTenExteriorCuts F → OriginalLowCore F → CriticalContactCuts F → SaturatedContactCuts F → SixSpokesAboveEight F → RankTenExteriorNine F → RankTenEightBudget F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=11 → CounterexampleOrdinaryBounds F → RankElevenOrdinaryCoverageCuts F → OriginalLowCore F → CriticalContactCuts F → SaturatedContactCuts F → SixSpokesAboveEight F → RankElevenWidthFive F → RankElevenRetention F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hc : highCount G≤13) : ∃ S, 14≤S.card ∧ Safe G S := by
  exact safe_fourteen_of_thirteen_high_remaining_width
    (fun F hf hh hn ha b c e q t sat six old => excludeTen F hf hh hn ha b c e q t sat six old
      (rank_ten_original_eight_twenty_four hf hh hn ha))
    (fun F hf hh hn ha b c q t sat six old => excludeEleven F hf hh hn ha b c q t sat six old
      (rank_eleven_original_retention hf hh hn ha)) hG hc


theorem transversal_of_thirteen_high_remaining_retention
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=10 → CounterexampleOrdinaryBounds F → RankTenTightPivotCuts F → RankTenExteriorCuts F → OriginalLowCore F → CriticalContactCuts F → SaturatedContactCuts F → SixSpokesAboveEight F → RankTenExteriorNine F → RankTenEightBudget F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=11 → CounterexampleOrdinaryBounds F → RankElevenOrdinaryCoverageCuts F → OriginalLowCore F → CriticalContactCuts F → SaturatedContactCuts F → SixSpokesAboveEight F → RankElevenWidthFive F → RankElevenRetention F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hc : highCount G≤13) : G.cliqueTransversalNumber≤53 :=
  (exists_safe_iff_transversal_le (k:=14) hG (by decide)).mp
    (safe_fourteen_of_thirteen_high_remaining_retention excludeTen excludeEleven hG hc)

#print axioms safe_fourteen_of_thirteen_high_remaining_retention
#print axioms transversal_of_thirteen_high_remaining_retention
end Erdos151.Order67
