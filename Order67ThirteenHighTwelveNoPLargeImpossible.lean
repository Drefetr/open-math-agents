import Order67ThirteenHighTwelveNoPNineImpossible
import Order67ThirteenHighTwelveNoPTenMixedImpossibleRound4
import Order67ThirteenHighTwelveNoPLargeIsolation
import Order67ThirteenHighTwelveEightTenImpossible

/-! With no grade-ten eight-spoke high, at most eight highs have eight spokes. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem rank_twelve_no_p_eight_spoke_count_le_eight
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) : (H.filter (fun x => spokes G H x = 8)).card ≤ 8 := by
  let U := H.filter fun x => spokes G H x = 8
  change U.card ≤ 8
  by_contra! h
  have hCases : U.card = 9 ∨ U.card = 10 ∨ 11 ≤ U.card := by omega
  rcases hCases with h9 | h10 | h11
  · exact rank_twelve_no_p_nine_eight_spokes_impossible ctx hH hAlpha hP h9
  · exact rank_twelve_no_p_ten_mixed_impossible_round4 ctx hH hAlpha hP h10
  · exact rank_twelve_no_p_eleven_eight_spokes_impossible ctx hH hAlpha hP h11

#print axioms rank_twelve_no_p_eight_spoke_count_le_eight

open Classical in
theorem thirteen_high_rank_twelve_eight_spoke_count_le_eight
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G = 13)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hAlpha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)
    (H.filter (fun x => spokes G H x = 8)).card ≤ 8 := by
  intro H
  have hH : H.card = 13 := hHigh
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! h
    exact hv (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hSp (v : Fin 67) (_ : v ∈ H) : spokes G H v ≤ 8 := bare_low_spokes_le_eight hG hNo14 hLow v
  exact rank_twelve_no_p_eight_spoke_count_le_eight ⟨hG,hNo14,by omega,hLow,hSp⟩ hH hAlpha
    (RankTwelveCrossing.thirteen_high_rank_twelve_eight_ten_empty hG hHigh hNo14 hAlpha)

#print axioms thirteen_high_rank_twelve_eight_spoke_count_le_eight
end Erdos151.Order67
