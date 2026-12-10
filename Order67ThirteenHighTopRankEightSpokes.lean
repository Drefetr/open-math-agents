import Order67ThirteenHighTopRankEmptyPCounts
import Order67PEmptyFiveComplete

/-! Every remaining independence-thirteen counterexample has eight eight-spoke highs. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem thirteen_high_top_rank_has_eight_eight_spoke_highs
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G = 13)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hAlpha : G.indepNum = 13) :
    let H := (univ : Finset (Fin 67)).filter fun v => 6 ≤ bareDegree G v
    eightTenHighs G H = ∅ ∧ (H.filter fun y => spokes G H y = 8).card = 8 := by
  intro H
  have hH : H.card = 13 := hHigh
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! hLarge
    exact hv (mem_filter.mpr ⟨mem_univ _,hLarge⟩)
  have hSpokes (v : Fin 67) (_ : v ∈ H) : spokes G H v ≤ 8 :=
    thirteen_thirteen_spokes_le_eight hG hNo14 hLow v
  obtain ⟨hP,hCount⟩ := thirteen_high_top_rank_eight_spoke_counts hG hHigh hNo14 hAlpha
  refine ⟨hP,hCount.resolve_left ?_⟩
  exact noP_five_eight_spoke_impossible hG hNo14 hH hLow hSpokes hAlpha hP

#print axioms thirteen_high_top_rank_has_eight_eight_spoke_highs
end Erdos151.Order67.ThirteenHighThirteen
