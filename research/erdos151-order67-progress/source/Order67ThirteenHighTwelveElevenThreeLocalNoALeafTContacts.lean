import Order67ThirteenHighTwelveElevenThreeLocalNoALeafTenHubProfile

/-! The external-to-old crossing consists entirely of (9,6) highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_eleven_three_no_a_no_ten_external_two_contacts_to_nine_six
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hNoA : ∀ y ∈ bareRow G u ∩ H, ¬ (bareDegree G y = 9 ∧ spokes G H y = 7))
    (hNoTen : ∀ y ∈ bareRow G u ∩ H, bareDegree G y ≠ 10)
    (hw : w ∈ (H \ bareRow G u).erase u) :
    bareContacts G ((bareRow G u ∩ H).filter (fun y => spokes G H y = 6)) w = 2 := by
  let S := bareRow G u ∩ H
  let W := (H \ bareRow G u).erase u
  let D := S.filter (fun y => spokes G H y = 6)
  have hCross := rank_twelve_eleven_three_local_row_without_nine_seven_exact_crossings c hH hAlpha hSpokes
    huH hu11 hu3 hNoA
  have hTypes := rank_twelve_eleven_three_local_row_no_nine_seven_or_ten_old_types c hH hAlpha hSpokes
    huH hu11 hu3 hNoA hNoTen
  have he : D.filter (Bare G w) = S.filter (Bare G w) := by
    ext y
    simp only [D, mem_filter]
    constructor
    · rintro ⟨⟨hyS, _⟩, hwy⟩
      exact ⟨hyS, hwy⟩
    · rintro ⟨hyS, hwy⟩
      have hyw : Bare G y w := ⟨hwy.1.symm, fun ⟨a, hya, hwa⟩ => hwy.2 ⟨a, hwa, hya⟩⟩
      have hPos : 1 ≤ bareContacts G W y := by
        apply Nat.succ_le_of_lt
        exact card_pos.mpr ⟨w, mem_filter.mpr ⟨hw, hyw⟩⟩
      have hh := hCross.1 y hyS
      change bareContacts G W y = 2 * (7 - spokes G H y) at hh
      rcases hTypes.1 y hyS with hLeaf | hT
      · omega
      · exact ⟨⟨hyS, hT.2⟩, hwy⟩
  change (D.filter (Bare G w)).card = 2
  rw [he]
  exact hCross.2 w hw

#print axioms rank_twelve_eleven_three_no_a_no_ten_external_two_contacts_to_nine_six
end Erdos151.Order67
