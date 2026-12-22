import Order67ThirteenHighTwelveElevenThreeLocalNoANoExternalA

/-! No-A unique-hub branch has the stronger grade/deficit envelope. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_eleven_three_unique_hub_no_a_no_old_ten_grade_deficit_bound
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10)
    (hNoA : ∀ y ∈ bareRow G u ∩ H, ¬ (bareDegree G y = 9 ∧ spokes G H y = 7))
    (hNoTen : ∀ y ∈ bareRow G u ∩ H, bareDegree G y ≠ 10)
    (hxH : x ∈ H) (hxu : x ≠ u) : bareDegree G x ≤ 8 + (7 - spokes G H x) := by
  have hxCap := rank_twelve_eleven_three_unique_hub_no_a_no_old_ten_grade_cap c hH hAlpha hSpokes
    huH hu11 hu3 hUnique hNoA hNoTen hxH hxu
  have hsCap := hSpokes x hxH
  by_cases hs7 : spokes G H x = 7
  · have hxNot9 : bareDegree G x ≠ 9 := by
      intro hx9
      by_cases hxB : x ∈ bareRow G u
      · exact hNoA x (mem_inter.mpr ⟨hxB, hxH⟩) ⟨hx9, hs7⟩
      · have hxW : x ∈ (H \ bareRow G u).erase u := mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨hxH, hxB⟩⟩
        exact rank_twelve_eleven_three_unique_hub_no_a_no_old_ten_no_external_nine_seven c hH hAlpha hSpokes
          huH hu11 hu3 hUnique hNoA hNoTen hxW hx9 hs7
    omega
  · omega

#print axioms rank_twelve_eleven_three_unique_hub_no_a_no_old_ten_grade_deficit_bound
end Erdos151.Order67
