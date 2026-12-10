import Order67ThirteenHighTwelveElevenThreeFourFinish

/-! Rank twelve excludes (11,3) highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_twelve_no_grade_eleven_three_spokes
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3) : False := by
  obtain ⟨ v, hvH, hvu, hv11, hv4 ⟩ := rank_twelve_eleven_three_forces_eleven_four_hub
    c hH hAlpha hSpokes huH hu11 hu3
  exact rank_twelve_no_eleven_three_four_hubs c hH hAlpha hSpokes huH hu11 hu3 hvH hvu hv11 hv4

#print axioms rank_twelve_no_grade_eleven_three_spokes
end Erdos151.Order67
