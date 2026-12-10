import Order67ThirteenHighTwelveElevenThreeLocalNoAExternalNoTen

/-! Grade-nine cap for all highs except the unique hub in the no-A branch. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_eleven_three_unique_hub_no_a_no_old_ten_grade_cap
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10)
    (hNoA : ∀ y ∈ bareRow G u ∩ H, ¬ (bareDegree G y = 9 ∧ spokes G H y = 7))
    (hNoTen : ∀ y ∈ bareRow G u ∩ H, bareDegree G y ≠ 10)
    (hxH : x ∈ H) (hxu : x ≠ u) : bareDegree G x ≤ 9 := by
  by_cases hxB : x ∈ bareRow G u
  · have hh := rank_twelve_eleven_three_local_row_no_nine_seven_or_ten_old_types c hH hAlpha hSpokes
      huH hu11 hu3 hNoA hNoTen
    rcases hh.1 x (mem_inter.mpr ⟨hxB, hxH⟩) with h | h <;> omega
  · have hxW : x ∈ (H \ bareRow G u).erase u := mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨hxH, hxB⟩⟩
    exact rank_twelve_eleven_three_unique_hub_no_a_no_old_ten_external_grade_le_nine c hH hAlpha hSpokes
      huH hu11 hu3 hUnique hNoA hNoTen hxW

#print axioms rank_twelve_eleven_three_unique_hub_no_a_no_old_ten_grade_cap
end Erdos151.Order67
