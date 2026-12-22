import Order67ThirteenHighTwelveRefinedMarkCases
import Order67ThirteenHighTwelveGradeNinePopulation
import Order67ThirteenHighTwelvePositiveHighWidth
import Order67ThirteenHighTwelveGradeElevenPure
import Order67ThirteenHighTwelveRegularThreeMarkProfile
import Order67ThirteenHighTwelvePositiveMarkBounds
import Order67ThirteenHighTwelveThreeMarksTenOne

/-! Large-grade witnesses, independent high width and simultaneous low fibres in an original rank-twelve graph. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

def RankTwelveLargeGradeCuts (G : SimpleGraph (Fin 67)) : Prop :=
  let H := (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)
  let M := H.filter (fun z => spokes G H z = 8)
  let A := H.filter (fun z => bareDegree G z = 9)
  RankTwelveResidualCuts G ∧
    (∃ z, 9 ≤ bareDegree G z) ∧
    ((∀ z ∈ H, bareDegree G z ≤ 9) → 1 ≤ M.card ∧ 2 ≤ A.card ∧ (M.card ≤ 2 → 4 ≤ A.card)) ∧
    (∀ x : Fin 67, bareDegree G x = 11 → 1 ≤ M.card ∧ M.card ≤ 2 ∧
      M.card ≤ spokes G H x ∧ spokes G H x ≤ 4 ∧ PureAt G x ∧ G.degree x = 11) ∧
    (1 ≤ M.card →
      (∃ x ∈ H, ∃ y ∈ H, x ≠ y ∧ ¬ G.Adj x y ∧ 9 ≤ bareDegree G x ∧ 9 ≤ bareDegree G y) ∧
      (∀ I : Finset (Fin 67), G.IsIndepSet I → (I ∩ H).card ≤ 11) ∧
      (∀ x ∈ H, bareDegree G x + M.card ≤ 11 + spokes G H x) ∧
      AfterIsolation.PositiveMarkBounds G H ∧
      (M.card = 3 → ∀ x ∈ H, bareDegree G x = 10 → spokes G H x ≠ 1) ∧
      (M.card = 3 → (∀ z ∈ H, spokes G H z ≠ 8 → bareDegree G z = 9 ∧ spokes G H z = 7) →
        AfterIsolation.RegularThreeMarkProfile G H))

theorem rank_twelve_original_large_grade_cuts {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ S, Safe G S → S.card ≤ 13)
    (ha : G.indepNum = 12) : RankTwelveLargeGradeCuts G := by
  let H := (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)
  have hH : H.card = 13 := hc
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! hg
    exact hv (mem_filter.mpr ⟨mem_univ _,hg⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun v _ => bare_low_spokes_le_eight hG hn hLow v⟩
  refine ⟨rank_twelve_original_residual_cuts hG hc hn ha,rank_twelve_original_maximum_grade_at_least_nine hG hc hn ha,
    rank_twelve_original_grade_nine_population hG hc hn ha,fun _ hx => rank_twelve_original_grade_eleven_pure hG hc hn ha hx,?_⟩
  intro hm
  have h := AfterIsolation.original_graph_after_isolation hG hc hn ha hm
  have hP := RankTwelveCrossing.thirteen_high_rank_twelve_eight_ten_empty hG hc hn ha
  obtain ⟨hW,hS⟩ := AfterIsolation.original_positive_high_width_and_spokes hG hc hn ha hm
  exact ⟨AfterIsolation.original_positive_marks_independent_large_pair hG hc hn ha hm,hW,hS,
    AfterIsolation.positive_mark_bounds ctx hH ha hP h (SevenSpokes.original_graph_pointwise_grade_spoke_cap hG hc hn ha),
    fun h3 _ hx hb hs => RankTwelveSupport.three_marks_no_grade_ten_one_spoke ctx hH ha
      (fun _ hv => (mem_filter.mp hv).2) hP h h3 hx hb hs,
    AfterIsolation.regular_three_mark_profile ctx hH ha hP h⟩

#print axioms rank_twelve_original_large_grade_cuts
end Erdos151.Order67
