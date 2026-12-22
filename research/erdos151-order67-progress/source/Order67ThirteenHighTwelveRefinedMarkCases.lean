import Order67ThirteenHighTwelveMarkReduction
import Order67ThirteenHighTwelveFourOmitted
import Order67ThirteenHighTwelveThreeMarkMaximumWidth
import Order67ThirteenHighTwelveMaximumMarkedSwap
import Order67ThirteenHighTwelveRegularCycleReservoir
import Order67ThirteenHighTwelveRegularSupportBounds

/-! Original rank-twelve cut restrictions with the width-ten exclusion at zero marks. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

def RankTwelveResidualCuts (G : SimpleGraph (Fin 67)) : Prop :=
  let H := (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)
  let M := H.filter (fun z => spokes G H z = 8)
  RankTwelveMarkCases G ∧
  (M.card = 0 →
    (∀ I : Finset (Fin 67), G.IsIndepSet I → I.card = 12 → 4 ≤ (H \ I).card ∧ (I ∩ H).card ≤ 9) ∧
    ∃ (r w : Nat) (hw : r+w=13) (B : SimpleGraph (Fin r)) (m : Fin w → Nat),
      4 ≤ r ∧ r ≤ 5 ∧ B ∈ RankTwelveSupport.smallCoreList r ∧ Monotone m ∧
      (∀ j, m j < 2^r) ∧ RankTwelveSupport.CutPossible hw B m) ∧
  (1 ≤ M.card →
    (∀ I : Finset (Fin 67), G.IsIndepSet I → I.card = 12 →
      let k := (I ∩ M).card
      let w := (I ∩ H).card
      2*M.card ≤ 2+3*k ∧ 68+4*M.card ≤ 12*w+3*k ∧ 6 ≤ w ∧
      (M.card = 3 → 2 ≤ k ∧ 7 ≤ w) ∧ (2 ≤ M.card → k < M.card → 7 ≤ w)) ∧
    (∃ I : Finset (Fin 67), G.IsIndepSet I ∧ I.card = 12 ∧ ∀ x ∈ M \ I, 2 ≤ bareContacts G (I \ H) x) ∧
    (M.card = 3 → (∀ z ∈ H, spokes G H z ≠ 8 → bareDegree G z = 9 ∧ spokes G H z = 7) →
      AfterIsolation.RegularThreeMarkCycles G H ∧ AfterIsolation.RegularThreeMarkLowBounds G H))

theorem rank_twelve_original_residual_cuts {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ S, Safe G S → S.card ≤ 13)
    (ha : G.indepNum = 12) : RankTwelveResidualCuts G := by
  let H := (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)
  let M := H.filter (fun z => spokes G H z = 8)
  unfold RankTwelveResidualCuts
  have hH : H.card = 13 := hc
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! hg
    exact hv (mem_filter.mpr ⟨mem_univ _,hg⟩)
  have hSp (v : Fin 67) (_ : v ∈ H) : spokes G H v ≤ 8 := bare_low_spokes_le_eight hG hn hLow v
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,hSp⟩
  refine ⟨rank_twelve_original_mark_cases hG hc hn ha,?_,?_⟩
  · intro hm
    change M.card = 0 at hm
    have h7 (v : Fin 67) (hv : v ∈ H) : spokes G H v ≤ 7 := by
      have h8 := hSp v hv
      by_contra! hg
      have hh : v ∈ M := mem_filter.mpr ⟨hv,by omega⟩
      have hp := card_pos.mpr ⟨v,hh⟩
      omega
    exact ⟨fun _ hI hCard => RankTwelveSupport.rank_twelve_zero_mark_maximum_omits_four_highs
      hG hc hn ha hI hCard h7,RankTwelveSupport.four_to_five_cut_of_original hG hc hn ha h7⟩
  · intro hm
    have h := AfterIsolation.original_graph_after_isolation hG hc hn ha hm
    have hP := RankTwelveCrossing.thirteen_high_rank_twelve_eight_ten_empty hG hc hn ha
    refine ⟨?_,?_,?_⟩
    · intro I hI hCard
      obtain ⟨h1,h2,h3,h4,h5⟩ := AfterIsolation.positive_maximum_width_and_marks ctx hH ha h hI hCard
      exact ⟨h1,h2,h3,fun he => ⟨h4 he,AfterIsolation.three_mark_maximum_width_at_least_seven
        ctx hH ha hP h he hI hCard⟩,h5⟩
    · obtain ⟨I,hI,hCard,hTwo,_⟩ := AfterIsolation.exists_maximum_with_two_contacts_per_omitted_mark ctx hH ha hP h
      exact ⟨I,hI,hCard,hTwo⟩
    · intro he hRows
      exact ⟨AfterIsolation.three_marks_all_nine_seven_cycles_and_reservoir ctx hH ha hP h he hRows,
        AfterIsolation.three_marks_regular_support_low_bounds ctx hH ha hP h he hRows⟩

#print axioms rank_twelve_original_residual_cuts
end Erdos151.Order67
