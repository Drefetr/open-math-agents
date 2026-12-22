import Order67ThirteenHighTwelveNoPTenMixedEightsRegularRound4
import Order67ThirteenHighTwelveNoPTenMixedCentersNineRound4
import Order67ThirteenHighTwelveNoPTenMixedNineSevenPureRound4
/-! All thirteen highs have grade nine and are pure. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open Classical in
theorem rank_twelve_no_p_ten_mixed_all_highs_nine_pure_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h10 : (H.filter fun x => spokes G H x = 8).card = 10) :
    ∀ p ∈ H, bareDegree G p = 9 ∧ PureAt G p := by
  let U := H.filter (fun x => spokes G H x = 8)
  let X := H \ U
  have hEights := rank_twelve_no_p_ten_mixed_eights_regular_round4 ctx hH hAlpha hP h10
  have hCenters := rank_twelve_no_p_ten_mixed_centers_grade_nine_round4 ctx hH hAlpha hP h10
  have hNine : ∀ p ∈ H, bareDegree G p = 9 := by
    intro p hpH
    by_cases hpU : p ∈ U
    · exact (hEights p hpU).1
    · exact (hCenters p (mem_sdiff.mpr ⟨ hpH,hpU⟩)).2
  have hCap : ∀ p ∈ H, bareDegree G p ≤ 9 := fun p hp => (hNine p hp).le
  intro p hpH
  by_cases hpU : p ∈ U
  · exact ⟨ hNine p hpH,(hEights p hpU).2.2⟩
  · have hpX : p ∈ X := mem_sdiff.mpr ⟨ hpH,hpU⟩
    have hp7 := (hCenters p hpX).1
    exact ⟨ hNine p hpH,rank_twelve_no_p_ten_mixed_nine_seven_pure_round4 ctx hAlpha hCap (hNine p hpH) hp7⟩
#print axioms rank_twelve_no_p_ten_mixed_all_highs_nine_pure_round4
end Erdos151.Order67
