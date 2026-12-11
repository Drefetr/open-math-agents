import Order67ThirteenHighTwelveNoEightElevenANoGradeTen

/-! The remaining A/grade-ten range is seven through nine. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_twelve_no_eight_a_grade_ten_seven_to_nine
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7) :
    7 ≤ (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card ∧
      (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card ≤ 9 := by
  have hBounds := rank_twelve_no_eight_a_grade_ten_card_bounds c hH hAlpha hSpokes hpH hp10 hvH hv9 hv7
  have hNot10 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card ≠ 10 := by
    intro he
    exact rank_twelve_no_eight_ten_a_no_grade_ten c hH hAlpha hSpokes he hpH hp10 hvH hv9 hv7
  have hNot11 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card ≠ 11 := by
    intro he
    exact rank_twelve_no_eight_eleven_a_no_grade_ten c hH hAlpha hSpokes he hpH hp10 hvH hv9 hv7
  omega

#print axioms rank_twelve_no_eight_a_grade_ten_seven_to_nine
end Erdos151.Order67
