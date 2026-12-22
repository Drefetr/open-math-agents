import Order67ThirteenHighTwelveNoEightLowTenATerminalTwoD
import Order67ThirteenHighTwelveNoEightNineSevenTerminalFourALowExclusive
import Order67TwelveHighUpperEightTen

namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)

open Classical in
theorem rank_twelve_no_eight_low_ten_a_five_exclusive_lows
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hp4 : spokes G H p ≤ 4)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7) :
    5 ≤ (TwelveHighUpper.exclusiveLows G H v).card := by
  obtain ⟨J, hJ, hLocal, hJ11, hWidth, hKeep, hRet, hTotal⟩ :=
    rank_twelve_no_eight_nine_seven_six_high_terminal c hH hAlpha hSpokes hvH hv9 hv7
  have hFour := (rank_twelve_no_eight_low_ten_a_terminal_four_a_two_d c hH hAlpha hSpokes
    hpH hp10 hp4 hvH hv9 hv7 hJ hLocal hJ11 hWidth hKeep hRet hTotal).1
  have hSub : (J \ H).filter (Bare G v) ⊆ TwelveHighUpper.exclusiveLows G H v := by
    intro x hx
    obtain ⟨hxJ, hvx⟩ := mem_filter.mp hx
    obtain ⟨hxJ, hxH⟩ := mem_sdiff.mp hxJ
    apply mem_filter.mpr
    refine ⟨?_, hvx, ?_⟩
    . simp [lows, hxH]
    . intro y hyH hyx
      by_contra hyv
      exact (rank_twelve_no_eight_nine_seven_terminal_four_a_low_exclusive c hH hAlpha hSpokes
        hvH hJ hLocal hJ11 hWidth hRet hTotal hFour hxJ hxH hvx hyH hyv) hyx
  have hc := card_le_card hSub
  change bareContacts G (J \ H) v ≤ _ at hc
  omega

#print axioms rank_twelve_no_eight_low_ten_a_five_exclusive_lows
end Erdos151.Order67
