import Order67ThirteenHighTwelveNoEightNineANoTwoPRD
import Order67ThirteenHighTwelveNoEightNineANoTwoPTwoR
import Order67ThirteenHighTwelveNoEightNineANoTwoPTwoD

/-! Nine A and two P cannot have both other exterior highs deficient. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_twelve_no_eight_nine_a_two_p_no_two_deficient
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p r q s : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA9 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 9)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hrH : r ∈ H) (hr10 : bareDegree G r = 10) (hpr : p ≠ r)
    (hqH : q ∈ H) (hq9 : bareDegree G q ≤ 9) (hq6 : spokes G H q ≤ 6)
    (hsH : s ∈ H) (hs9 : bareDegree G s ≤ 9) (hs6 : spokes G H s ≤ 6) (hqs : q ≠ s) : False := by
  have hProfile := rank_twelve_no_eight_nine_a_two_p_deficient_d_or_r_profile c hH hAlpha hSpokes hA9
    hpH hp10 hrH hr10 hpr hqH hq9 hq6 hsH hs9 hs6 hqs
  obtain ⟨hq9', hs9', hq5, hs5, hOne⟩ := hProfile
  rcases hOne with hqFive | hsFive
  . by_cases hsFive : spokes G H s = 5
    . exact rank_twelve_no_eight_nine_a_no_two_p_two_r c hH hAlpha hSpokes hA9
        hpH hp10 hrH hr10 hpr hqH hq9' hqFive hsH hs9' hsFive hqs
    . have hsSix : spokes G H s = 6 := by omega
      exact rank_twelve_no_eight_nine_a_no_two_p_r_d c hH hAlpha hSpokes hA9
        hpH hp10 hrH hr10 hpr hqH hq9' hqFive hsH hs9' hsSix hqs
  . by_cases hqFive : spokes G H q = 5
    . exact rank_twelve_no_eight_nine_a_no_two_p_two_r c hH hAlpha hSpokes hA9
        hpH hp10 hrH hr10 hpr hqH hq9' hqFive hsH hs9' hsFive hqs
    . have hqSix : spokes G H q = 6 := by omega
      exact rank_twelve_no_eight_nine_a_no_two_p_r_d c hH hAlpha hSpokes hA9
        hpH hp10 hrH hr10 hpr hsH hs9' hsFive hqH hq9' hqSix hqs.symm

#print axioms rank_twelve_no_eight_nine_a_two_p_no_two_deficient
end Erdos151.Order67
