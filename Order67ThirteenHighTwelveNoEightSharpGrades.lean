import Order67ThirteenHighTwelveNoEightNoTenSix

/-! The no-eight rank-twelve branch has the sharp grade/deficit envelope. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_twelve_no_eight_grade_ten_spokes_le_five
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hwH : w ∈ H) (hw10 : bareDegree G w = 10) : spokes G H w ≤ 5 := by
  have hs := rank_twelve_grade_ten_spokes_le_six c hH hAlpha hSpokes hwH hw10
  have hn : spokes G H w ≠ 6 := fun he => rank_twelve_no_eight_no_ten_six c hH hAlpha hSpokes hwH hw10 he
  omega

open Classical in
theorem rank_twelve_no_eight_sharp_grade_deficit_bound
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7) (hwH : w ∈ H) :
    2 * bareDegree G w ≤ 18 + (7 - spokes G H w) := by
  have hb := rank_twelve_no_eight_high_grade_le_ten c hH hAlpha hSpokes hwH
  have hs := hSpokes w hwH
  by_cases he : bareDegree G w = 10
  · have hc := rank_twelve_no_eight_grade_ten_spokes_le_five c hH hAlpha hSpokes hwH he
    omega
  · omega

#print axioms rank_twelve_no_eight_grade_ten_spokes_le_five
#print axioms rank_twelve_no_eight_sharp_grade_deficit_bound
end Erdos151.Order67
