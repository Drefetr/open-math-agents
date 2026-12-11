import Order67ThirteenHighTwelveEightTenSixImpossible
import Order67ThirteenHighTwelveSevenSpokeP3P2Only
import Order67ThirteenHighTwelveSevenSpokeP3P2Impossible

/-! None of the possible positive counts of grade-ten eight-spoke highs survives. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem rank_twelve_eight_ten_seven_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h7 : (eightTenHighs G H).card = 7) : False := by
  obtain ⟨_,⟨F⟩⟩ := rank_twelve_seven_ten_p3_p2_only ctx hH hAlpha h7
  exact seven_ten_p3_p2_impossible ctx hH hAlpha F

open Classical in
theorem thirteen_high_rank_twelve_eight_ten_empty
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G = 13)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hAlpha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)
    eightTenHighs G H = ∅ := by
  intro H
  obtain ⟨_,hRange⟩ := thirteen_high_rank_twelve_eight_ten_range_zero_or_seven hG hHigh hNo14 hAlpha
  change eightTenHighs G H = ∅ ∨ (eightTenHighs G H).card = 7 at hRange
  rcases hRange with h | h7
  · exact h
  · have hH : H.card = 13 := hHigh
    have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
      by_contra! h
      exact hv (mem_filter.mpr ⟨mem_univ _,h⟩)
    have hSp (v : Fin 67) (_ : v ∈ H) : spokes G H v ≤ 8 := bare_low_spokes_le_eight hG hNo14 hLow v
    exact (rank_twelve_eight_ten_seven_impossible ⟨hG,hNo14,by omega,hLow,hSp⟩ hH hAlpha h7).elim

#print axioms rank_twelve_eight_ten_seven_impossible
#print axioms thirteen_high_rank_twelve_eight_ten_empty
end Erdos151.Order67.RankTwelveCrossing
