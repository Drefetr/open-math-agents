import Order67ThirteenHighTwelveNoEightTenANonadjacentTensImpossible

/-! Ten A highs allow at most one grade-ten high. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_twelve_no_eight_ten_a_unique_grade_ten
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p r v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA10 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 10)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hrH : r ∈ H) (hr10 : bareDegree G r = 10)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7) : p = r := by
  by_contra hpr
  by_cases hBare : Bare G p r
  . exact rank_twelve_no_eight_ten_a_adjacent_tens_impossible c hH hAlpha hSpokes
      hA10 hpH hp10 hrH hr10 hBare hvH hv9 hv7
  . exact rank_twelve_no_eight_ten_a_nonadjacent_tens_impossible c hH hAlpha hSpokes
      hA10 hpH hp10 hrH hr10 hpr hBare hvH hv9 hv7

#print axioms rank_twelve_no_eight_ten_a_unique_grade_ten
end Erdos151.Order67
