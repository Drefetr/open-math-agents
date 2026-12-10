import Order67ThirteenHighTwelveElevenThreeTwoHubsFinish
import Order67ThirteenHighTwelveElevenTwoFinish
import Order67ThirteenHighTwelveElevenZeroFinish

/-! Any (11,3) hub forces a distinct (11,4) hub. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_twelve_eleven_three_forces_eleven_four_hub
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3) :
    ∃ v ∈ H, v ≠ u ∧ bareDegree G v = 11 ∧ spokes G H v = 4 := by
  by_contra hNone
  have hUnique : ∀ v ∈ H, v ≠ u → bareDegree G v ≤ 10 := by
    intro v hvH hvu
    have hc := rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes hvH
    by_contra hn
    have hv11 : bareDegree G v = 11 := by omega
    have hs := rank_twelve_grade_eleven_spokes_le_four c hH hAlpha hSpokes hvH hv11
    have hn0 : spokes G H v ≠ 0 := fun he =>
      rank_twelve_no_grade_eleven_zero_spokes c hH hAlpha hSpokes hvH hv11 he
    have hn1 : spokes G H v ≠ 1 := fun he =>
      rank_twelve_no_grade_eleven_one_spoke c hH hAlpha hSpokes hvH hv11 he
    have hn2 : spokes G H v ≠ 2 := fun he =>
      rank_twelve_no_grade_eleven_two_spokes c hH hAlpha hSpokes hvH hv11 he
    have hn3 : spokes G H v ≠ 3 := fun he =>
      rank_twelve_no_two_eleven_three_hubs c hH hAlpha hSpokes huH hu11 hu3 hvH hvu hv11 he
    have hv4 : spokes G H v = 4 := by omega
    exact hNone ⟨ v, hvH, hvu, hv11, hv4 ⟩
  exact rank_twelve_no_unique_eleven_three_hub c hH hAlpha hSpokes huH hu11 hu3 hUnique

#print axioms rank_twelve_eleven_three_forces_eleven_four_hub
end Erdos151.Order67
