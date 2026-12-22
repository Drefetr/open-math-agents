import Order67ThirteenHighTwelveSevenSpokePointwiseCap
import Order67ThirteenHighTwelveSevenSpokeMixedFive
import Order67ThirteenHighTwelveAfterIsolationAssembly
import Order67ThirteenHighTwelveEightTenImpossible
import Order67ThirteenHighTwelveNoPAtMostFive

/-! Discharge the full-five boundary and apply the pointwise cap in the original graph. -/
namespace Erdos151.Order67.SevenSpokes

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

theorem pointwise_bound : AfterIsolation.PointwiseBound := by
  intro G H ctx hH hAlpha hP hm
  apply pointwise_grade_spoke_cap ctx hH hAlpha hP hm
  intro x u hxH hx10 hx7 huH hu8 hux e he12 hWidth hm5 he5
  have hNoEleven : ∀ z ∈ H, bareDegree G z = 11 → spokes G H z ≠ 6 := by
    intro z hzH hz11 hz6
    exact no_eleven_six_root ctx hH hAlpha hP hm hzH hz11 hz6
  exact ten_seven_no_full_five_mark_endpoint ctx hH hAlpha hP hNoEleven
    hxH hx10 hx7 huH hu8 hux e he12 hWidth hm5 he5

theorem original_graph_pointwise_grade_spoke_cap {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hHigh : highCount G = 13)
    (hNo14 : ∀ I, Safe G I → I.card ≤ 13) (hAlpha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter (fun x => 6 ≤ bareDegree G x)
    ∀ x ∈ H, bareDegree G x ≤ 9 + (7 - spokes G H x) := by
  intro H
  have hH : H.card = 13 := hHigh
  have hLow (x : Fin 67) (hx : x ∉ H) : bareDegree G x ≤ 5 := by
    by_contra! hb
    exact hx (mem_filter.mpr ⟨mem_univ _,hb⟩)
  have hSp (x : Fin 67) (_ : x ∈ H) : spokes G H x ≤ 8 := bare_low_spokes_le_eight hG hNo14 hLow x
  have ctx : ManyHigh.Context G H := ⟨hG,hNo14,by omega,hLow,hSp⟩
  have hP : TwelveHighUpper.eightTenHighs G H = ∅ :=
    RankTwelveCrossing.thirteen_high_rank_twelve_eight_ten_empty hG hHigh hNo14 hAlpha
  have hm : (H.filter fun x => spokes G H x = 8).card ≤ 5 :=
    thirteen_high_rank_twelve_eight_spoke_count_le_five hG hHigh hNo14 hAlpha
  exact pointwise_bound ctx hH hAlpha hP hm

#print axioms pointwise_bound
#print axioms original_graph_pointwise_grade_spoke_cap
end Erdos151.Order67.SevenSpokes
