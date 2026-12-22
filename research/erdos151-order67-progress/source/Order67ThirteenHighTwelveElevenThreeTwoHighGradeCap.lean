import Order67ThirteenHighTwelveElevenThreeTwoHighNewNine

/-! In the remaining case, only the hub and four external highs can exceed eight. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_eleven_three_two_high_grade_cap_away_from_hub
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G u) J)
    (hxH : x ∈ H) (hxu : x ≠ u) : bareDegree G x ≤ 9 := by
  by_cases hxB : x ∈ bareRow G u
  · have hh := rank_twelve_eleven_three_two_high_old_highs_are_eight_seven c hH hAlpha hSpokes
      huH hu11 hu3 hJ hStep (mem_inter.mpr ⟨hxB, hxH⟩)
    omega
  · have hxW : x ∈ (H \ bareRow G u).erase u := mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨hxH, hxB⟩⟩
    by_contra! hn
    exact rank_twelve_eleven_three_two_high_no_large_external c hH hAlpha hSpokes
      huH hu11 hu3 hJ hStep hxW (by omega)

#print axioms rank_twelve_eleven_three_two_high_grade_cap_away_from_hub
end Erdos151.Order67
