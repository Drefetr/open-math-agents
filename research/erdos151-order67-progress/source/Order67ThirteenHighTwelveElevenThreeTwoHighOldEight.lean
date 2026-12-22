import Order67ThirteenHighTwelveElevenThreeTwoHighNoLarge

/-! All old highs are (8,7) leaves in the remaining two-new-high case. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_eleven_three_two_high_old_highs_are_eight_seven
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u z : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G u) J)
    (hz : z ∈ bareRow G u ∩ H) : bareDegree G z = 8 ∧ spokes G H z = 7 := by
  have hSat := rank_twelve_eleven_three_bare_row_successor_saturation c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep
  have hNew := rank_twelve_eleven_three_successor_selects_exactly_two_new_highs c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep
  obtain ⟨q, hq⟩ := card_pos.mp (by omega : 0 < ((J ∩ H) \ bareRow G u).card)
  have hqJ := (mem_inter.mp (mem_sdiff.mp hq).1).1
  have hqH := (mem_inter.mp (mem_sdiff.mp hq).1).2
  have hqB := (mem_sdiff.mp hq).2
  have hzH := (mem_inter.mp hz).2
  have huz := (mem_filter.mp (mem_inter.mp hz).1).2
  have hz7 := hSat.2.2.2 z (mem_inter.mpr ⟨hSat.2.1 hz, hzH⟩)
  have hz9cap := rank_twelve_eleven_three_new_high_old_high_grade_le_nine c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep hqJ hqH hqB hzH huz
  have hn9 : bareDegree G z ≠ 9 := by
    intro hz9
    obtain ⟨w, hw, hwGrade⟩ := rank_twelve_eleven_three_old_nine_forces_large_omitted_high c hH hAlpha hSpokes
      huH hu11 hu3 hJ hStep hz hz9
    exact rank_twelve_eleven_three_two_high_no_large_external c hH hAlpha hSpokes
      huH hu11 hu3 hJ hStep (mem_sdiff.mp hw).1 hwGrade
  have hzu : Bare G z u := ⟨huz.1.symm, fun ⟨a, hza, hua⟩ => huz.2 ⟨a, hua, hza⟩⟩
  have hPos : 1 ≤ bareContacts G H z := by
    apply Nat.succ_le_of_lt
    exact card_pos.mpr ⟨u, mem_filter.mpr ⟨huH, hzu⟩⟩
  have hCut := (bare_row_cut (G := G) (H := H) z).1
  have hCut2 := (bare_row_cut (G := G) (H := H) z).2
  change (bareRow G z ∩ H).card + spokes G H z = bareDegree G z at hCut
  change (bareRow G z ∩ H).card = bareContacts G H z at hCut2
  constructor <;> omega

#print axioms rank_twelve_eleven_three_two_high_old_highs_are_eight_seven
end Erdos151.Order67
