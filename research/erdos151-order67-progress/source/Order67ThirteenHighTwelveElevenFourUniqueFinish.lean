import Order67ThirteenHighTwelveElevenFourUniqueTripleFinish

/-! A unique (11,4) hub is impossible. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_no_unique_eleven_four_hub
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu4 : spokes G H u = 4)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10) : False := by
  obtain ⟨ a, ha, ha9, ha7 ⟩ := rank_twelve_eleven_four_has_old_nine_seven
    c hH hAlpha hSpokes huH hu11 hu4
  obtain ⟨ T, hT3, hInd, hSub, hKeep, hSum, hDelta ⟩ :=
    rank_twelve_eleven_four_nine_seven_forces_external_triple c hH hAlpha hSpokes
      huH hu11 hu4 (mem_inter.mp ha).2 (mem_filter.mp (mem_inter.mp ha).1).2 ha9 ha7
  obtain ⟨ q, hqT, hq10, hq5, hq3, hGrades ⟩ :=
    rank_twelve_eleven_four_unique_hub_external_triple_profile c hH hAlpha hSpokes
      huH hu11 hu4 hUnique hT3 hInd hSub hSum
  exact rank_twelve_eleven_four_unique_hub_no_external_rich_triple c hH hAlpha hSpokes
    huH hu11 hu4 hUnique hT3 hInd hSub hqT hq10

#print axioms rank_twelve_no_unique_eleven_four_hub
end Erdos151.Order67
