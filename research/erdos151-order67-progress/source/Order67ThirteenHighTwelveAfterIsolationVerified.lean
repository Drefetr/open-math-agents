import Order67ThirteenHighTwelveAfterIsolationFromPointwise
import Order67ThirteenHighTwelveSevenSpokePointwiseComplete

/-! The positive-mark structural conclusion and weighted bound on the original graph. -/
namespace Erdos151.Order67.AfterIsolation

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

theorem verified_goal : Goal := goal_of_pointwise SevenSpokes.pointwise_bound

theorem original_graph_after_isolation {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hHigh : highCount G = 13)
    (hNo14 : ∀ I, Safe G I → I.card ≤ 13) (hAlpha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter (fun x => 6 ≤ bareDegree G x)
    1 ≤ (H.filter fun x => spokes G H x = 8).card → Conclusion G H :=
  original_graph_after_isolation_of_pointwise SevenSpokes.pointwise_bound hG hHigh hNo14 hAlpha

theorem original_graph_future_probe_bound {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hHigh : highCount G = 13)
    (hNo14 : ∀ I, Safe G I → I.card ≤ 13) (hAlpha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter (fun x => 6 ≤ bareDegree G x)
    1 ≤ (H.filter fun x => spokes G H x = 8).card → ∀ J : Finset (Fin 67),
      3 * (∑ x ∈ J, bareDegree G x) + 3 * ((J ∩ H).filter (fun x => spokes G H x = 8)).card ≤
        15 * J.card + 12 * (J ∩ H).card + 2 * (∑ x ∈ J ∩ H, (7 - spokes G H x)) := by
  intro H hm J
  exact original_graph_future_probe_bound_of_goal verified_goal hG hHigh hNo14 hAlpha hm
    (thirteen_high_rank_twelve_eight_spoke_count_le_five hG hHigh hNo14 hAlpha) J

#print axioms verified_goal
#print axioms original_graph_after_isolation
#print axioms original_graph_future_probe_bound
end Erdos151.Order67.AfterIsolation
