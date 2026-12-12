import Order67ThirteenHighTwelveAfterIsolation
import Order67ThirteenHighTwelveEightTenImpossible

/-! Apply the positive-mark grade inequalities to supports in the original order-67 graph. -/
namespace Erdos151.Order67.AfterIsolation

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

theorem original_graph_future_probe_bound_of_goal (hAfter : Goal)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G = 13)
    (hNo14 : ∀ I, Safe G I → I.card ≤ 13) (hAlpha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter (fun x => 6 ≤ bareDegree G x)
    let m := (H.filter fun x => spokes G H x = 8).card
    1 ≤ m → m ≤ 5 → ∀ J : Finset (Fin 67),
      3 * (∑ x ∈ J, bareDegree G x) + 3 * ((J ∩ H).filter (fun x => spokes G H x = 8)).card ≤
        15 * J.card + 12 * (J ∩ H).card + 2 * (∑ x ∈ J ∩ H, (7 - spokes G H x)) := by
  intro H m hPos hTop J
  have hH : H.card = 13 := hHigh
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! h
    exact hv (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hSp (v : Fin 67) (_ : v ∈ H) : spokes G H v ≤ 8 := bare_low_spokes_le_eight hG hNo14 hLow v
  have ctx : ManyHigh.Context G H := ⟨hG,hNo14,by omega,hLow,hSp⟩
  have hP : TwelveHighUpper.eightTenHighs G H = ∅ :=
    RankTwelveCrossing.thirteen_high_rank_twelve_eight_ten_empty hG hHigh hNo14 hAlpha
  have h := hAfter ctx hH hAlpha hP hPos hTop
  exact future_probe_bound J h (marked_grade h) (ctx.raw_partition_bound J)

#print axioms original_graph_future_probe_bound_of_goal
end Erdos151.Order67.AfterIsolation
