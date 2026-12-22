import Order67ThirteenHighTwelveNoEightNineATwoPDeficientNoLowSix
import Order67ThirteenHighTwelveNoEightNineANoTwoPTwoD

/-! Two deficient exterior highs cannot both have six spokes at nine A. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_twelve_no_eight_nine_a_two_p_deficient_one_at_most_five
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p r q s : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA9 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 9)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hrH : r ∈ H) (hr10 : bareDegree G r = 10) (hpr : p ≠ r)
    (hqH : q ∈ H) (hq9 : bareDegree G q ≤ 9) (hq6 : spokes G H q ≤ 6)
    (hsH : s ∈ H) (hs9 : bareDegree G s ≤ 9) (hs6 : spokes G H s ≤ 6) (hqs : q ≠ s) :
    spokes G H q ≤ 5 ∨ spokes G H s ≤ 5 := by
  by_contra hn
  have hqSix : spokes G H q = 6 := by omega
  have hsSix : spokes G H s = 6 := by omega
  have hqNine : bareDegree G q = 9 := by
    by_contra he
    have hqEight : bareDegree G q ≤ 8 := by omega
    exact rank_twelve_no_eight_nine_a_two_p_two_deficient_no_low_six c hH hAlpha hSpokes hA9
      hpH hp10 hrH hr10 hpr hqH hqEight hqSix hsH hs9 hs6 hqs
  have hsNine : bareDegree G s = 9 := by
    by_contra he
    have hsEight : bareDegree G s ≤ 8 := by omega
    exact rank_twelve_no_eight_nine_a_two_p_two_deficient_no_low_six c hH hAlpha hSpokes hA9
      hpH hp10 hrH hr10 hpr hsH hsEight hsSix hqH hq9 hq6 hqs.symm
  exact rank_twelve_no_eight_nine_a_no_two_p_two_d c hH hAlpha hSpokes hA9
    hpH hp10 hrH hr10 hpr hqH hqNine hqSix hsH hsNine hsSix hqs

#print axioms rank_twelve_no_eight_nine_a_two_p_deficient_one_at_most_five
end Erdos151.Order67
