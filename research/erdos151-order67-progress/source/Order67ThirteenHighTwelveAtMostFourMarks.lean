import Order67FiveMarkedRanksComplete
import Order67ThirteenHighTwelveAfterIsolationVerified
import Order67ThirteenHighTwelveNoPAtMostFive

/-! The original graph at independence twelve has at most four eight-spoke highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open scoped Classical

theorem thirteen_high_rank_twelve_eight_spoke_count_le_four
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G = 13)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hAlpha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter (fun x => 6 ≤ bareDegree G x)
    (H.filter (fun x => spokes G H x = 8)).card ≤ 4 := by
  intro H
  have hH : H.card = 13 := hHigh
  have hLow (x : Fin 67) (hx : x ∉ H) : bareDegree G x ≤ 5 := by
    by_contra! hb
    exact hx (mem_filter.mpr ⟨mem_univ _,hb⟩)
  have hSp (x : Fin 67) (_ : x ∈ H) : spokes G H x ≤ 8 := bare_low_spokes_le_eight hG hNo14 hLow x
  have hP : eightTenHighs G H = ∅ :=
    RankTwelveCrossing.thirteen_high_rank_twelve_eight_ten_empty hG hHigh hNo14 hAlpha
  have hm : (H.filter (fun x => spokes G H x = 8)).card ≤ 5 :=
    thirteen_high_rank_twelve_eight_spoke_count_le_five hG hHigh hNo14 hAlpha
  by_contra! hFive
  have h := AfterIsolation.original_graph_after_isolation hG hHigh hNo14 hAlpha (show
    1 ≤ (H.filter (fun x => spokes G H x = 8)).card by omega)
  exact FiveMarkedRanks.five_isolated_impossible hG hNo14 hH hLow hSp (Or.inl hAlpha)
    hP (by omega) (fun u hu hu8 => (h.1 u hu hu8).1)

#print axioms thirteen_high_rank_twelve_eight_spoke_count_le_four
end Erdos151.Order67
