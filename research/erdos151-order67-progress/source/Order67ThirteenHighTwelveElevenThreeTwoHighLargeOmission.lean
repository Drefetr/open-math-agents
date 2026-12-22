import Order67ThirteenHighTwelveElevenThreeTwoNewHigh

/-! An old (9,7) high forces a large omitted external high. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_eleven_three_old_nine_forces_large_omitted_high
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u z : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G u) J)
    (hz : z ∈ bareRow G u ∩ H) (hz9 : bareDegree G z = 9) :
    ∃ w ∈ ((H \ bareRow G u).erase u) \ J, 10 ≤ bareDegree G w := by
  let W := (H \ bareRow G u).erase u
  have hSat := rank_twelve_eleven_three_bare_row_successor_saturation c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep
  have hzH := (mem_inter.mp hz).2
  have huz := (mem_filter.mp (mem_inter.mp hz).1).2
  have hz7 := hSat.2.2.2 z (mem_inter.mpr ⟨hSat.2.1 hz, hzH⟩)
  obtain ⟨T, hT3, hTind, hTsub, hTcontains, hGrade, hDef⟩ :=
    rank_twelve_eleven_three_nine_seven_forces_external_triple c hH hAlpha hSpokes
      huH hu11 hu3 hzH huz hz9 hz7
  change T ⊆ W at hTsub
  have hSome : ∃ y ∈ T, 10 ≤ bareDegree G y := by
    by_contra! hn
    have hh := sum_le_sum (s := T) (show ∀ y ∈ T, bareDegree G y ≤ 9 from by
      intro y hy
      have h := hn y hy
      omega)
    rw [sum_const, smul_eq_mul, hT3] at hh
    omega
  obtain ⟨w, hwT, hwGrade⟩ := hSome
  have hwW := hTsub hwT
  have hwH := (mem_sdiff.mp (mem_of_mem_erase hwW)).1
  have hwJ : w ∉ J := by
    intro hwJ
    have hw7 := hSat.2.2.2 w (mem_inter.mpr ⟨hwJ, hwH⟩)
    have hCap := rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes hwH
    by_cases hw11 : bareDegree G w = 11
    · have hs := rank_twelve_grade_eleven_spokes_le_four c hH hAlpha hSpokes hwH hw11
      omega
    · have hw10 : bareDegree G w = 10 := by omega
      have hs := rank_twelve_grade_ten_spokes_le_six c hH hAlpha hSpokes hwH hw10
      omega
  exact ⟨w, mem_sdiff.mpr ⟨hwW, hwJ⟩, hwGrade⟩

#print axioms rank_twelve_eleven_three_old_nine_forces_large_omitted_high
end Erdos151.Order67
