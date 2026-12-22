import Order67ThirteenHighCriticalContactsCutoff
import Order67Generalisation13SaturatedDeficit

namespace Erdos151.Order67
open Finset SimpleGraph
open scoped Classical

def SaturatedContactCuts (G : SimpleGraph (Fin 67)) : Prop :=
  SaturatedBelowFourteen G ∧
  (∀ v, 8≤bareDegree G v → ¬G13.Dominates G v →
    (∑ y∈univ.filter (Bare G v), (13-bareDegree G y))+(G.degree v-bareDegree G v)≤56) ∧
  (∀ v, 8≤bareDegree G v → 7≤(univ.filter fun y => Bare G v y ∧ bareDegree G y≤5).card →
    G13.Dominates G v)

theorem safe_fourteen_of_thirteen_high_remaining_saturated
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=10 → CounterexampleOrdinaryBounds F → RankTenTightPivotCuts F → RankTenExteriorCuts F → OriginalLowCore F → CriticalContactCuts F → SaturatedContactCuts F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=11 → CounterexampleOrdinaryBounds F → RankElevenOrdinaryCoverageCuts F → OriginalLowCore F → CriticalContactCuts F → SaturatedContactCuts F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hc : highCount G≤13) : ∃ S, 14≤S.card ∧ Safe G S := by
  by_contra no
  have hn (T) (ht : Safe G T) : T.card≤13 := by
    by_contra! lt
    exact no ⟨T,lt,ht⟩
  obtain ⟨F,hf,ch,cap,_,sat⟩ := saturated_counterexample hG hc hn
  have bad : ¬∃ S, 14≤S.card ∧ Safe F S := by
    rintro ⟨S,hS,h⟩
    have := cap S h
    omega
  have hh : highCount F=13 := by
    by_contra ne
    exact bad (safe_fourteen_of_at_most_twelve_highs hf (by omega))
  have lo := indepNum_ge_nine_of_no_safe_fourteen hf cap
  have hi := indepNum_le_thirteen_of_no_safe_fourteen bad
  have a9 : F.indepNum≠9 := fun eq => bad (safe_fourteen_of_thirteen_highs_of_independence_nine hf hh eq)
  have a13 : F.indepNum≠13 := thirteen_high_independence_thirteen_impossible hf hh cap
  have a12 : F.indepNum≠12 := G13.rank_twelve_original_impossible hf hh cap
  have ranks : F.indepNum=10 ∨ F.indepNum=11 := by omega
  have core := G14.rank_ten_eleven_original_marked_core_size F hf hh cap ranks
  have crit := original_critical_contact_cuts hf hh cap ranks
  have facts : SaturatedContactCuts F := ⟨sat,fun v hv => G13.saturated_missing_marked_deficit hf cap v hv sat,
    G13.saturated_seven_dominates hf hh cap ranks sat⟩
  have bounds := original_counterexample_ordinary_bounds hf cap (by omega)
  rcases ranks with ha|ha
  · have cuts : RankTenTightPivotCuts F :=
      ⟨⟨rank_ten_original_exact_column_cuts hf hh cap ha,
        fun x => rank_ten_original_eight_high_pivot_ordinary_coverage hf hh ha x⟩,
       fun x hx h8 => ⟨RankTenJoint.rank_ten_original_eight_neighbours_high_excess_le_eleven hf hh cap ha x hx h8,
         RankTenJoint.rank_ten_original_eight_neighbour_grades_le_twenty_six hf hh cap ha x hx h8⟩⟩
    exact excludeTen F hf hh cap ha bounds cuts (RankTenJoint.rank_ten_original_eight_exterior_budget hf hh cap ha)
      core crit facts
  · have cuts : RankElevenOrdinaryCoverageCuts F :=
      ⟨rank_eleven_original_finite_rooted_row_cuts hf hh cap ha,
       fun _ _ hi hd hx => rank_eleven_original_ordinary_missed_bounds hf ha.le cap hi hd hx⟩
    exact excludeEleven F hf hh cap ha bounds cuts core crit facts

theorem transversal_of_thirteen_high_remaining_saturated
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=10 → CounterexampleOrdinaryBounds F → RankTenTightPivotCuts F → RankTenExteriorCuts F → OriginalLowCore F → CriticalContactCuts F → SaturatedContactCuts F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=11 → CounterexampleOrdinaryBounds F → RankElevenOrdinaryCoverageCuts F → OriginalLowCore F → CriticalContactCuts F → SaturatedContactCuts F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hc : highCount G≤13) : G.cliqueTransversalNumber≤53 :=
  (exists_safe_iff_transversal_le (k:=14) hG (by decide)).mp
    (safe_fourteen_of_thirteen_high_remaining_saturated excludeTen excludeEleven hG hc)

#print axioms safe_fourteen_of_thirteen_high_remaining_saturated
#print axioms transversal_of_thirteen_high_remaining_saturated
end Erdos151.Order67
