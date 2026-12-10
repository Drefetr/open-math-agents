import Order67ThirteenHighTwelveElevenThreeLocalNoATwoTightT

/-! Each external high has two (9,6) old bare neighbors in the four-T branch. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_eleven_three_local_no_a_no_ten_external_two_nine_six
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hNoA : ∀ x ∈ bareRow G u ∩ H, ¬ (bareDegree G x = 9 ∧ spokes G H x = 7))
    (hNoTen : ∀ x ∈ bareRow G u ∩ H, bareDegree G x ≠ 10)
    (hw : w ∈ (H \ bareRow G u).erase u) :
    ∃ a b, a ≠ b ∧ a ∈ bareRow G u ∩ H ∧ b ∈ bareRow G u ∩ H ∧
      Bare G w a ∧ Bare G w b ∧ bareDegree G a = 9 ∧ spokes G H a = 6 ∧
      bareDegree G b = 9 ∧ spokes G H b = 6 := by
  let S := bareRow G u ∩ H
  let W := (H \ bareRow G u).erase u
  let F := S.filter (Bare G w)
  have hCross := rank_twelve_eleven_three_local_row_without_nine_seven_exact_crossings c hH hAlpha hSpokes
    huH hu11 hu3 hNoA
  have hTypes := rank_twelve_eleven_three_local_row_no_nine_seven_or_ten_old_types c hH hAlpha hSpokes
    huH hu11 hu3 hNoA hNoTen
  have hF2 : F.card = 2 := hCross.2 w hw
  obtain ⟨a, b, hab, he⟩ := card_eq_two.mp hF2
  have haF : a ∈ F := he.symm ▸ mem_insert_self a {b}
  have hbF : b ∈ F := he.symm ▸ mem_insert_of_mem (mem_singleton_self b)
  have haS := (mem_filter.mp haF).1
  have hbS := (mem_filter.mp hbF).1
  have hwa := (mem_filter.mp haF).2
  have hwb := (mem_filter.mp hbF).2
  have hType (x : Fin 67) (hxF : x ∈ F) : bareDegree G x = 9 ∧ spokes G H x = 6 := by
    have hxS := (mem_filter.mp hxF).1
    have hwx := (mem_filter.mp hxF).2
    have hxw : Bare G x w := ⟨hwx.1.symm, fun ⟨z, hxz, hwz⟩ => hwx.2 ⟨z, hwz, hxz⟩⟩
    have hPos : 1 ≤ bareContacts G W x := by
      apply Nat.succ_le_of_lt
      exact card_pos.mpr ⟨w, mem_filter.mpr ⟨hw, hxw⟩⟩
    have hh := hCross.1 x hxS
    change bareContacts G W x = 2 * (7 - spokes G H x) at hh
    rcases hTypes.1 x hxS with hLeaf | hT
    · omega
    · exact hT
  have haT := hType a haF
  have hbT := hType b hbF
  exact ⟨a, b, hab, haS, hbS, hwa, hwb, haT.1, haT.2, hbT.1, hbT.2⟩

#print axioms rank_twelve_eleven_three_local_no_a_no_ten_external_two_nine_six
end Erdos151.Order67
