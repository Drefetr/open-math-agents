import Order67TwelveHighUpperRankTwelveEight
import Order67TwelveHighUpperRankTwelveSmallClose
import Order67TwelveHighTwelveSmallEightSaturated

/-! The independence-twelve case when a high has eight bare low neighbors. -/
namespace Erdos151.Order67

open Finset SimpleGraph ElevenHighThirteen

open Classical in
theorem safe_fourteen_of_twelve_highs_of_independence_twelve_of_eight_spoke_high
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G = 12)
    (hAlpha : G.indepNum = 12)
    (hEight : (TwelveHighUpper.eightSpokeHighs G
      (univ.filter fun v => 6 ≤ bareDegree G v)).Nonempty) :
    ∃ S, 14 ≤ S.card ∧ Safe G S := by
  by_contra hNoSafe
  have hNo14 (S : Finset (Fin 67)) (hSafe : Safe G S) : S.card ≤ 13 := by
    by_contra! hLarge
    exact hNoSafe ⟨S, by omega, hSafe⟩
  let H := (univ : Finset (Fin 67)).filter fun v => 6 ≤ bareDegree G v
  have hH12 : H.card = 12 := hHigh
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! hLarge
    exact hv (mem_filter.mpr ⟨mem_univ v, hLarge⟩)
  let c : TwelveHighUpper.Context G H :=
    ⟨⟨hG, hNo14, hH12.le.trans (by decide), hLow,
      fun v _ => bare_low_spokes_le_eight hG hNo14 hLow v⟩, hH12, by omega⟩
  by_cases hSix : 6 ≤ (TwelveHighUpper.eightSpokeHighs G H).card
  · exact c.rank_twelve_impossible_of_at_least_six_eights hAlpha hSix
  · obtain ⟨u, hu⟩ := hEight
    have hFew : (TwelveHighUpper.eightSpokeHighs G H).card ≤ 5 := by omega
    have hOne : 1 ≤ (TwelveHighUpper.eightSpokeHighs G H).card := card_pos.mpr ⟨u, hu⟩
    have hIso := c.small_eights_isolated hAlpha hFew
    exact c.impossible_of_small_isolated_eight_spoke_class hAlpha hFew
      (fun _ hv hs => c.twelve_small_seven_spoke_grade_le_eight hIso hAlpha hOne hFew hv hs) hu

#print axioms safe_fourteen_of_twelve_highs_of_independence_twelve_of_eight_spoke_high

end Erdos151.Order67
