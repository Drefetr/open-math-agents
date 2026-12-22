import Order67ThirteenHighTwelveNoEightLowTenDElevenKeepHubFourPrivate
import Order67ThirteenHighTwelveNoEightLowTenDLocalTenFourPrivate
import Order67ThirteenHighTwelveNoEightNineSixSuccessorChain

/-! The low-spoke grade-ten and (9,7) configuration is impossible. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_twelve_no_eight_low_ten_d_four_private
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p v d : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hp4 : spokes G H p ≤ 4)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (hd : d ∈ (H \ (H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7))).erase p) :
    4 ≤ (lowTenDPrivate G H ((H \ (H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7))).erase p) p d).card := by
  have hdH : d ∈ H := (mem_sdiff.mp (mem_erase.mp hd).2).1
  have hdType := rank_twelve_no_eight_low_ten_six_a_outside_all_d c hH hAlpha hSpokes
    hpH hp10 hp4 hvH hv9 hv7 d hd
  have hSum := rank_twelve_no_eight_low_ten_d_high_row_sum c hH hAlpha hSpokes
    hpH hp10 hp4 hvH hv9 hv7 hd
  rcases rank_twelve_no_eight_nine_six_successor_with_chain c hH hAlpha hSpokes
    hdH hdType.1 hdType.2.1 (by omega) with hTen | hEleven
  . obtain ⟨I, hI, hLocal, hI10, hWidth, hRet, hTotal⟩ := hTen
    exact rank_twelve_no_eight_low_ten_d_local_ten_four_private c hH hAlpha hSpokes
      hpH hp10 hp4 hvH hv9 hv7 hd hI hLocal hI10 hWidth hRet hTotal
  . obtain ⟨J, hJ, hLocal, hJ11, hWidth, hRet, hTotal, hChain⟩ := hEleven
    by_cases hpJ : p ∈ J
    . exact rank_twelve_no_eight_low_ten_d_eleven_retained_hub_four_private c hH hAlpha hSpokes
        hpH hp10 hp4 hvH hv9 hv7 hd hJ hLocal hJ11 hWidth hpJ hRet hTotal
    . have hc := rank_twelve_no_eight_low_ten_d_eleven_omitted_hub_five_private c hH hAlpha hSpokes
        hpH hp10 hp4 hvH hv9 hv7 hd hJ hLocal hJ11 hChain hpJ hTotal
      omega

open Classical in
theorem rank_twelve_no_eight_low_ten_with_a_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hp4 : spokes G H p ≤ 4)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7) : False := by
  apply rank_twelve_no_eight_low_ten_four_d_private_impossible c hH hAlpha hSpokes
    hpH hp10 hp4 hvH hv9 hv7
  intro d hd
  exact rank_twelve_no_eight_low_ten_d_four_private c hH hAlpha hSpokes
    hpH hp10 hp4 hvH hv9 hv7 hd

#print axioms rank_twelve_no_eight_low_ten_d_four_private
#print axioms rank_twelve_no_eight_low_ten_with_a_impossible
end Erdos151.Order67
