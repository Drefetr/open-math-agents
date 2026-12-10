import Order67ThirteenHighTwelveElevenThreeLocalUniqueExternalCount

/-! A unique degree-eleven hub with three spokes is impossible. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_no_unique_eleven_three_hub
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10) : False := by
  obtain ⟨ v, hv, hv9, hv7 ⟩ := rank_twelve_eleven_three_unique_hub_has_old_nine_seven
    c hH hAlpha hSpokes huH hu11 hu3 hUnique
  obtain ⟨ T, hT3, hIndT, hSub, hKeep, hSum, hDelta ⟩ :=
    rank_twelve_eleven_three_nine_seven_forces_external_triple c hH hAlpha hSpokes
      huH hu11 hu3 (mem_inter.mp hv).2 (mem_filter.mp (mem_inter.mp hv).1).2 hv9 hv7
  obtain ⟨ hExact, ⟨ q, hqT, hq10, hq45 ⟩, ⟨ w, hwT, hw9, hw7 ⟩ ⟩ :=
    rank_twelve_eleven_three_unique_hub_external_triple_profile c hH hAlpha hSpokes
      huH hu11 hu3 hUnique hT3 hIndT hSub hSum hDelta
  obtain ⟨ s, hs, hws ⟩ := rank_twelve_eleven_three_external_triple_nine_seven_has_old_neighbor
    c hH hAlpha hSpokes huH hu11 hu3 hUnique hT3 hIndT hSub hwT hw9 hw7
  have hw := hSub hwT
  have hq := hSub hqT
  have hq5 : spokes G H q = 5 := rank_twelve_eleven_three_unique_hub_external_a_forces_ten_five
    c hH hAlpha hSpokes huH hu11 hu3 hUnique hw hw9 hw7 hs hws hq hq10 (by omega)
  obtain ⟨ hWind, hA ⟩ := rank_twelve_eleven_three_unique_hub_external_a_quartet
    c hH hAlpha hSpokes huH hu11 hu3 hUnique hT3 hIndT hSub hwT hw9 hw7 hs hws hqT hq10 (by omega)
  exact rank_twelve_eleven_three_unique_hub_external_quartet_impossible c hH hAlpha hSpokes
    huH hu11 hu3 hUnique hq hq10 hq5 hWind hA

#print axioms rank_twelve_no_unique_eleven_three_hub
end Erdos151.Order67
