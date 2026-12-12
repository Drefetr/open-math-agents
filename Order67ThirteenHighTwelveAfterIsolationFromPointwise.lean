import Order67ThirteenHighTwelveAfterIsolationAssembly
import Order67ThirteenHighTwelveAfterIsolationOriginal
import Order67ThirteenHighTwelveTwoMarkOriginalCaller
import Order67ThirteenHighTwelveNoPAtMostFive

/-! The two-mark exclusion supplies the missing boundary in the actual consumer. -/
namespace Erdos151.Order67.AfterIsolation

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

theorem goal_of_pointwise (hPoint : PointwiseBound) : Goal := by
  apply goal_of_pointwise_and_two_marks hPoint
  intro G H ctx hH hAlpha hP hm _ hGrade _ x hxH hx10 hx6
  exact two_marks_original_no_ten_six ctx hH hAlpha hP hm hGrade hxH hx10 hx6

theorem original_graph_future_probe_bound_of_pointwise (hPoint : PointwiseBound)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G = 13)
    (hNo14 : ∀ I, Safe G I → I.card ≤ 13) (hAlpha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter (fun x => 6 ≤ bareDegree G x)
    let m := (H.filter fun x => spokes G H x = 8).card
    1 ≤ m → m ≤ 5 → ∀ J : Finset (Fin 67),
      3 * (∑ x ∈ J, bareDegree G x) + 3 * ((J ∩ H).filter (fun x => spokes G H x = 8)).card ≤
        15 * J.card + 12 * (J ∩ H).card + 2 * (∑ x ∈ J ∩ H, (7 - spokes G H x)) :=
  original_graph_future_probe_bound_of_goal (goal_of_pointwise hPoint) hG hHigh hNo14 hAlpha

theorem original_graph_after_isolation_of_pointwise (hPoint : PointwiseBound)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G = 13)
    (hNo14 : ∀ I, Safe G I → I.card ≤ 13) (hAlpha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter (fun x => 6 ≤ bareDegree G x)
    1 ≤ (H.filter fun x => spokes G H x = 8).card → Conclusion G H := by
  intro H hPos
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
  exact goal_of_pointwise hPoint ctx hH hAlpha hP hPos hm

#print axioms goal_of_pointwise
#print axioms original_graph_future_probe_bound_of_pointwise
#print axioms original_graph_after_isolation_of_pointwise
end Erdos151.Order67.AfterIsolation
