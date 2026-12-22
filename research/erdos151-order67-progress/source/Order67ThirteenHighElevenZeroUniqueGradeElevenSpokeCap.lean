import Order67ThirteenHighElevenZeroUniqueFourImpossible
import Order67ThirteenHighElevenOneUnconditional
import Order67ThirteenHighElevenTwoComplete
import Order67ThirteenHighElevenThreeComplete
import Order67ThirteenHighElevenFourComplete
import Order67ThirteenHighElevenFiveComplete
import Order67ThirteenHighElevenSixEights

/-! The unique grade-eleven hub has at most three spokes without eight-spoke highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_eleven_zero_unique_grade_eleven_spokes_le_three
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10) :
    spokes G H p ≤ 3 := by
  have hCap := rank_eleven_zero_eights_grade_eleven_spokes_le_four c hH hAlpha hZero hpH hp11
  by_contra! h
  exact rank_eleven_zero_unique_four_impossible c hH hAlpha hZero hpH hp11 (by omega) hUnique

#check rank_eleven_zero_unique_four_impossible
#print axioms rank_eleven_zero_unique_four_impossible
#check rank_eleven_zero_unique_grade_eleven_spokes_le_three
#print axioms rank_eleven_zero_unique_grade_eleven_spokes_le_three

theorem rank_eleven_no_eight_spokes
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11) :
    (isolates G H).card = 0 := by
  by_contra h
  have hSix : ¬ 6 ≤ (isolates G H).card :=
    rank_eleven_six_eights_impossible c hH hAlpha
  have hFive : (isolates G H).card ≤ 5 := by omega
  interval_cases hc : (isolates G H).card
  · exact h rfl
  · exact rank_eleven_one_eight_impossible c hH hAlpha hc
  · exact rank_eleven_two_eights_impossible c hH hAlpha hc
  · exact rank_eleven_three_eights_impossible c hH hAlpha hc
  · exact rank_eleven_four_eights_impossible c hH hAlpha hc
  · exact rank_eleven_five_eights_impossible c hH hAlpha hc

#print axioms rank_eleven_no_eight_spokes

theorem rank_eleven_unique_grade_eleven_spokes_le_three
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10) :
    spokes G H p ≤ 3 := by
  exact rank_eleven_zero_unique_grade_eleven_spokes_le_three c hH hAlpha (rank_eleven_no_eight_spokes c hH hAlpha) hpH hp11 hUnique

#check rank_eleven_unique_grade_eleven_spokes_le_three
#print axioms rank_eleven_unique_grade_eleven_spokes_le_three
end Erdos151.Order67
