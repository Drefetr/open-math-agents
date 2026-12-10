import Order67ThirteenHighTwelveElevenThreeTenFourSaturation

/-! The eight old highs are all nine-grade, seven-spoke probes. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_eleven_three_one_new_high_ten_four_old_highs_are_nine_seven
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u q w z : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G u) J)
    (hNew : ((J ∩ H) \ bareRow G u).card ≤ 1)
    (hqJ : q ∈ J) (hqH : q ∈ H) (hqB : q ∉ bareRow G u)
    (hwW : w ∈ (H \ bareRow G u).erase u) (hwJ : w ∉ J)
    (hw10 : bareDegree G w = 10) (hw4 : spokes G H w = 4)
    (hz : z ∈ bareRow G u ∩ H) : bareDegree G z = 9 ∧ spokes G H z = 7 := by
  let O := ((H \ bareRow G u).erase u) \ J
  have hCross := rank_twelve_eleven_three_one_new_high_ten_four_crossings_saturated c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep hNew hqJ hqH hqB hwW hwJ hw10 hw4 z hz
  change (O.filter (Bare G z)).card = 1 at hCross
  obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (O.filter (Bare G z)).card)
  have hxO := (mem_filter.mp hx).1
  have hxH := (mem_sdiff.mp (mem_of_mem_erase (mem_sdiff.mp hxO).1)).1
  have hxu := ne_of_mem_erase (mem_sdiff.mp hxO).1
  have hzx := (mem_filter.mp hx).2
  have huz := (mem_filter.mp (mem_inter.mp hz).1).2
  have hzu : Bare G z u := ⟨huz.1.symm, fun ⟨a, hza, hua⟩ => huz.2 ⟨a, hua, hza⟩⟩
  have hSub : ({u,x} : Finset (Fin 67)) ⊆ H.filter (Bare G z) := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact mem_filter.mpr ⟨huH, hzu⟩
    · exact mem_filter.mpr ⟨hxH, hzx⟩
  have hAtLeast := card_le_card hSub
  simp [hxu.symm] at hAtLeast
  change 2 ≤ bareContacts G H z at hAtLeast
  have hSat := rank_twelve_eleven_three_bare_row_successor_saturation c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep
  have hz7 := hSat.2.2.2 z (mem_inter.mpr ⟨hSat.2.1 hz, (mem_inter.mp hz).2⟩)
  have hz9 := rank_twelve_eleven_three_new_high_old_high_grade_le_nine c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep hqJ hqH hqB (mem_inter.mp hz).2 huz
  have hCut := (bare_row_cut (G := G) (H := H) z).1
  have hCut2 := (bare_row_cut (G := G) (H := H) z).2
  change (bareRow G z ∩ H).card + spokes G H z = bareDegree G z at hCut
  change (bareRow G z ∩ H).card = bareContacts G H z at hCut2
  constructor <;> omega

#print axioms rank_twelve_eleven_three_one_new_high_ten_four_old_highs_are_nine_seven
end Erdos151.Order67
