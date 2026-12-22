import Order67ThirteenHighTwelveElevenThreeLocalNoALeafPrivateUpper

/-! A unique (11,3) hub must have an old (9,7) high. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_eleven_three_unique_hub_has_old_nine_seven
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10) :
    ∃ y ∈ bareRow G u ∩ H, bareDegree G y = 9 ∧ spokes G H y = 7 := by
  by_contra! hNoAraw
  have hNoA : ∀ y ∈ bareRow G u ∩ H, ¬ (bareDegree G y = 9 ∧ spokes G H y = 7) := by
    intro y hy h
    exact hNoAraw y hy h.1 h.2
  have hNoTen : ∀ y ∈ bareRow G u ∩ H, bareDegree G y ≠ 10 := by
    intro y hy hy10
    exact rank_twelve_eleven_three_unique_hub_no_a_no_old_ten c hH hAlpha hSpokes
      huH hu11 hu3 hUnique hNoA hy hy10
  have hTypes := rank_twelve_eleven_three_local_row_no_nine_seven_or_ten_old_types c hH hAlpha hSpokes
    huH hu11 hu3 hNoA hNoTen
  obtain ⟨q, hq⟩ := card_pos.mp (by
    have hh := hTypes.2.2
    omega : 0 < ((bareRow G u ∩ H).filter (fun y => spokes G H y = 7)).card)
  have hqS := (mem_filter.mp hq).1
  have hq7 := (mem_filter.mp hq).2
  have hLower := rank_twelve_eleven_three_unique_hub_no_a_leaf_private_lower c hH hAlpha hSpokes
    huH hu11 hu3 hUnique hNoA hNoTen hqS hq7
  have hUpper := rank_twelve_eleven_three_unique_hub_no_a_leaf_private_upper c hH hAlpha hSpokes
    huH hu11 hu3 hUnique hNoA hNoTen hqS hq7
  omega

#print axioms rank_twelve_eleven_three_unique_hub_has_old_nine_seven
end Erdos151.Order67
