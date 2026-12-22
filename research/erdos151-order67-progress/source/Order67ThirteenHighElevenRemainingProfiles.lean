import Order67ThirteenHighElevenBareDegreeTenRound4
import Order67ThirteenHighElevenNoEightAllGradeNineElevenAFinish
import Order67ThirteenHighElevenTenExtra
import Order67ThirteenHighElevenZeroSixSpokeMatchedCutBridge
import Order67ThirteenHighElevenGradeLowerBound
import Order67ThirteenHighElevenZeroSixSpokeThreeNineSixImpossible
import Order67ThirteenHighElevenExceptionServedHubTerminal

/-! The grade and contact restrictions available to the consuming independence-eleven branch. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open scoped Classical

def RankElevenRemainingProfiles (G : SimpleGraph (Fin 67)) : Prop :=
  let H := (univ : Finset (Fin 67)).filter (fun v => 6 ≤ bareDegree G v)
  (∃ v ∈ H, 9 ≤ bareDegree G v) ∧ (∀ v, bareDegree G v ≤ 10) ∧ (∀ v ∈ H, spokes G H v ≤ 7) ∧
    ((∀ v ∈ H, bareDegree G v = 9) → (H.filter (fun v => spokes G H v = 7)).card ≤ 10) ∧
    ((∀ v ∈ H, spokes G H v ≤ 6) → (∀ v ∈ H, bareDegree G v ≤ 9) →
      4 ≤ (H.filter (fun v => bareDegree G v = 9 ∧ spokes G H v = 6)).card ∧
      ∀ u ∈ H, bareDegree G u = 9 → spokes G H u = 6 →
        ∃ v ∈ bareRow G u ∩ H, bareDegree G v ≤ 8 ∨ spokes G H v ≤ 4) ∧
    ((∀ v ∈ H, spokes G H v ≤ 6) → (∀ v ∈ H, bareDegree G v = 9) →
      ∀ p ∈ H, spokes G H p = 6 →
        ∃ q ∈ bareRow G p ∩ H, (spokes G H q = 3 ∨ spokes G H q = 4) ∧
          (∀ x ∈ bareRow G p ∩ H, x ≠ q → 5 ≤ spokes G H x) ∧
          (spokes G H q = 3 → ∀ x ∈ bareRow G p ∩ H, x ≠ q → spokes G H x = 6) ∧
          (spokes G H q = 4 → ∃ x ∈ bareRow G p ∩ H, x ≠ q ∧ spokes G H x = 6)) ∧
    ∀ x ∈ H, bareDegree G x = 10 →
      (spokes G H x = 5 → (∀ v, G.Adj x v → Bare G x v) ∧
        ((∃ y ∈ H, Bare G x y ∧ bareDegree G y = 10) ∨
          2 ≤ (H.filter (fun y => bareDegree G y = 9 ∧ spokes G H y = 7)).card)) ∧
      (∀ v, G.Adj x v → ¬ Bare G x v →
        4 * spokes G H x ≤ 10 + (if v ∈ H then 3 else 0) +
          (((insert v (bareRow G x)) ∩ H).filter (fun y => bareDegree G y = 9 ∧ spokes G H y = 7)).card)

theorem rank_eleven_original_remaining_profiles {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hHigh : highCount G = 13)
    (hNo : ∀ S, Safe G S → S.card ≤ 13) (hAlpha : G.indepNum = 11) : RankElevenRemainingProfiles G := by
  let H := (univ : Finset (Fin 67)).filter (fun v => 6 ≤ bareDegree G v)
  have hH : H.card = 13 := hHigh
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! hg
    exact hv (mem_filter.mpr ⟨mem_univ _,hg⟩)
  have hSp (v : Fin 67) (_ : v ∈ H) : spokes G H v ≤ 8 := bare_low_spokes_le_eight hG hNo hLow v
  have ctx : ManyHigh.Context G H := ⟨hG,hNo,by omega,hLow,hSp⟩
  refine ⟨rank_eleven_exists_high_grade_at_least_nine ctx hH hAlpha,
    thirteen_high_rank_eleven_bare_degree_le_ten_round4 hG hHigh hNo hAlpha,?_,
    thirteen_high_rank_eleven_all_grade_nine_a_count_le_ten hG hHigh hNo hAlpha,
    (fun h6 h9 => ⟨rank_eleven_grade_nine_six_spokes_at_least_four ctx hH hAlpha h6 h9,
      rank_eleven_original_nine_six_has_exceptional_high_neighbour hG hHigh hNo hAlpha h6 h9⟩),
    (fun h6 h9 _ hp hsp => rank_eleven_all_grade_nine_nine_six_hub_exception_structure
      ctx hH hAlpha h6 h9 hp hsp),
    rank_eleven_original_grade_ten_neighbours hG hHigh hNo hAlpha⟩
  intro v hv
  change spokes G H v ≤ 7
  have hs := hSp v hv
  by_contra! hh
  have hm : v ∈ isolates G H := mem_filter.mpr ⟨hv,by omega⟩
  rw [rank_eleven_eight_spoke_highs_empty ctx hH hAlpha] at hm
  exact notMem_empty v hm

#print axioms rank_eleven_original_remaining_profiles
end Erdos151.Order67
