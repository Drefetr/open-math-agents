import Order67ThirteenHighTopRankEightSpokes
import Order67PEmptyEightBareSinglesFinish
import Order67PEmptyEightZeroPairNonbareComplete

/-! Unconditional exclusion of independence thirteen at thirteen highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ThirteenHighThirteen

open Classical in
theorem thirteen_high_independence_thirteen_impossible
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G = 13)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hAlpha : G.indepNum = 13) : False := by
  let H := (univ : Finset (Fin 67)).filter fun v => 6 ≤ bareDegree G v
  have hH : H.card = 13 := hHigh
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! h
    exact hv (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hSpokes (v : Fin 67) (_ : v ∈ H) : spokes G H v ≤ 8 :=
    thirteen_thirteen_spokes_le_eight hG hNo14 hLow v
  obtain ⟨hP,hCount⟩ := thirteen_high_top_rank_has_eight_eight_spoke_highs hG hHigh hNo14 hAlpha
  obtain ⟨hOne,hNo,D,hD,E,hE,hDE,hD1,hE1,hDouble⟩ := noP_eight_zero_pair_two_single_centres
    hG hNo14 hH hLow hSpokes hAlpha hP hCount
  by_cases hBare : Bare G D E
  · exact noP_eight_zero_pair_bare_singles_impossible hG hNo14 hH hLow hSpokes hAlpha hP hCount
      hOne hNo hD hE hBare hD1 hE1 hDouble
  · exact noP_eight_zero_pair_nonbare_singles_impossible hG hNo14 hH hLow hSpokes hAlpha hP hCount
      hOne hNo hD hE hDE hBare hD1 hE1 hDouble

#print axioms thirteen_high_independence_thirteen_impossible
end Erdos151.Order67
