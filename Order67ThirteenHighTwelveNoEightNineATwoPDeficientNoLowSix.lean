import Order67ThirteenHighTwelveNoEightNineAAdjacentTwoPNoLowSix

/-! The exterior square with two P and two D cannot occur at nine A. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_nine_a_two_p_two_deficient_no_low_six
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p r q s : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA9 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 9)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hrH : r ∈ H) (hr10 : bareDegree G r = 10) (hpr : p ≠ r)
    (hqH : q ∈ H) (hq9 : bareDegree G q ≤ 8) (hq6 : spokes G H q = 6)
    (hsH : s ∈ H) (hs9 : bareDegree G s ≤ 9) (hs6 : spokes G H s ≤ 6) (hqs : q ≠ s)
    : False := by
  by_cases hprBare : Bare G p r
  . exact rank_twelve_no_eight_nine_a_adjacent_two_p_no_low_six c hH hAlpha hSpokes hA9
      hpH hp10 hrH hr10 hpr hqH hq9 hq6 hsH hs9 hs6 hqs hprBare
  . exact rank_twelve_no_eight_nine_a_nonadjacent_two_p_no_low_six c hH hAlpha hSpokes hA9
      hpH hp10 hrH hr10 hpr hqH hq9 hq6 hsH hs9 hs6 hqs hprBare

#print axioms rank_twelve_no_eight_nine_a_two_p_two_deficient_no_low_six
end Erdos151.Order67
