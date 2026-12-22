import Order67ThirteenHighSevenHighCutoff
import Order67ThirteenHighTenSixRefined
import Order67ThirteenHighTenFiveMate
import Order67ThirteenHighTenSevenExcessNineTerra

/-! Profiles of all remaining grade-ten centres and the maximum-set spoke budget. -/
namespace Erdos151.Order67
open Finset SimpleGraph RankTenJoint TenSlack
open ElevenHighThirteen (lows spokes)
open AtMostFiveHigh (ordinaryContacts)
open ManyHigh (bareRow)
open scoped Classical

def RankTenNeighbourProfiles (G : SimpleGraph (Fin 67)) : Prop :=
  let H := (univ : Finset (Fin 67)).filter fun z => 6≤bareDegree G z
  let d := bareContacts G H
  ∀ x, bareDegree G x=10 →
    let P := H.filter (Bare G x)
    let t := (P.filter fun v => bareDegree G v=10).card
    let B := ∑ v∈P,(bareDegree G v-5)
    let E := bareHighExcess G H (bareRow G x)
    5≤d x ∧ d x≤7 ∧
    (d x=5 →
      (46≤(∑ v∈P,bareDegree G v) ∧ (∑ v∈P,bareDegree G v)≤47 ∧
      27≤(∑ v∈P,spokes G H v) ∧ 28≤(∑ v∈P,ordinaryContacts G (lows H) v) ∧ 1≤t ∧ t≤3) ∧
      (∀ y, Bare G x y → bareDegree G y=10 → d y≤6)) ∧
    (d x=6 → 21≤B ∧ B≤24 ∧ 4≤E ∧ E≤7 ∧ 17+E≤B ∧ (∑ v∈P,d v)≤21 ∧
      (P.filter fun y => bareDegree G y=10 ∧ d y=5).card≤1 ∧
      (B=24 → ∃ y∈P,bareDegree G y=10 ∧ d y=5)) ∧
    (d x=7 → E≤9)

def MaximumSpokeBound (G : SimpleGraph (Fin 67)) : Prop :=
  let H := (univ : Finset (Fin 67)).filter fun z => 6≤bareDegree G z
  ∀ J : Finset (Fin 67), G.IsIndepSet J → J.card=G.indepNum → spokeLoss G H J+6*J.card≤73

theorem original_maximum_spoke_bound {G : SimpleGraph (Fin 67)}
    (hg : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ S, Safe G S → S.card≤13)
    (ha : G.indepNum=10 ∨ G.indepNum=11) : MaximumSpokeBound G := by
  unfold MaximumSpokeBound
  intro H J ji size
  have hH : H.card=13 := hc
  have low (v : Fin 67) (hv : v∉H) : bareDegree G v≤5 := by
    by_contra! h
    exact hv (mem_filter.mpr ⟨mem_univ _,h⟩)
  have c : ManyHigh.Context G H := ⟨hg,hn,by omega,low,fun v _ => bare_low_spokes_le_eight hg hn low v⟩
  exact maximum_spoke_loss c hH ha (original_six_spokes_above_eight hg hc hn ha) ji size

theorem rank_ten_original_neighbour_profiles {G : SimpleGraph (Fin 67)}
    (hg : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ S, Safe G S → S.card≤13)
    (ha : G.indepNum=10) : RankTenNeighbourProfiles G := by
  unfold RankTenNeighbourProfiles
  intro H d x gx P t B E
  refine ⟨?_,rank_ten_original_grade_ten_high_contacts_le_seven hg hc hn ha x gx,
    fun dx => ⟨rank_ten_original_five_profile hg hc hn ha x gx dx,
      rank_ten_original_five_mate hg hc hn ha x gx dx⟩,
    rank_ten_original_six_refined hg hc hn ha x gx,seven_pivot_high_excess_le_nine hg hc hn ha x gx⟩
  have hH : H.card=13 := hc
  have low (v : Fin 67) (hv : v∉H) : bareDegree G v≤5 := by
    by_contra! h
    exact hv (mem_filter.mpr ⟨mem_univ _,h⟩)
  have c : ManyHigh.Context G H := ⟨hg,hn,by omega,low,fun v _ => bare_low_spokes_le_eight hg hn low v⟩
  have xh : x∈H := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have a := grade_budget c hH ha (original_six_spokes_above_eight hg hc hn (Or.inl ha)) xh
  have := ManyHigh.bare_row_cut (G:=G) (H:=H) x
  unfold d
  omega

#print axioms original_maximum_spoke_bound
#print axioms rank_ten_original_neighbour_profiles

theorem safe_fourteen_of_thirteen_high_remaining_neighbour_profiles
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=10 → CounterexampleOrdinaryBounds F → RankTenTightPivotCuts F → RankTenExteriorCuts F → OriginalLowCore F → CriticalContactCuts F → SaturatedContactCuts F → SixSpokesAboveEight F → RankTenExteriorNine F → RankTenEightBudget F → RankTenExchange F → RankTenSevenHigh F → RankTenNeighbourProfiles F → MaximumSpokeBound F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=11 → CounterexampleOrdinaryBounds F → RankElevenOrdinaryCoverageCuts F → OriginalLowCore F → CriticalContactCuts F → SaturatedContactCuts F → SixSpokesAboveEight F → RankElevenWidthFive F → RankElevenRetention F → RankElevenNoTen F → MaximumSpokeBound F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hc : highCount G≤13) : ∃ S, 14≤S.card ∧ Safe G S := by
  exact safe_fourteen_of_thirteen_high_remaining_seven_high
    (fun F hf hh hn ha b c e q t sat six old current ex high =>
      excludeTen F hf hh hn ha b c e q t sat six old current ex high
        (rank_ten_original_neighbour_profiles hf hh hn ha) (original_maximum_spoke_bound hf hh hn (Or.inl ha)))
    (fun F hf hh hn ha b c q t sat six old current ex =>
      excludeEleven F hf hh hn ha b c q t sat six old current ex
        (original_maximum_spoke_bound hf hh hn (Or.inr ha))) hG hc


theorem transversal_of_thirteen_high_remaining_neighbour_profiles
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=10 → CounterexampleOrdinaryBounds F → RankTenTightPivotCuts F → RankTenExteriorCuts F → OriginalLowCore F → CriticalContactCuts F → SaturatedContactCuts F → SixSpokesAboveEight F → RankTenExteriorNine F → RankTenEightBudget F → RankTenExchange F → RankTenSevenHigh F → RankTenNeighbourProfiles F → MaximumSpokeBound F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=11 → CounterexampleOrdinaryBounds F → RankElevenOrdinaryCoverageCuts F → OriginalLowCore F → CriticalContactCuts F → SaturatedContactCuts F → SixSpokesAboveEight F → RankElevenWidthFive F → RankElevenRetention F → RankElevenNoTen F → MaximumSpokeBound F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hc : highCount G≤13) : G.cliqueTransversalNumber≤53 :=
  (exists_safe_iff_transversal_le (k:=14) hG (by decide)).mp
    (safe_fourteen_of_thirteen_high_remaining_neighbour_profiles excludeTen excludeEleven hG hc)

#print axioms safe_fourteen_of_thirteen_high_remaining_neighbour_profiles
#print axioms transversal_of_thirteen_high_remaining_neighbour_profiles
end Erdos151.Order67
