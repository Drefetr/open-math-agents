import Order67ThirteenHighTwelveElevenThreeNewHighUnique

namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
/-- The unique large omission has one of the three remaining profiles. -/
theorem rank_twelve_eleven_three_one_new_high_large_omission_profile
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u q w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G u) J)
    (hNew : ((J ∩ H) \ bareRow G u).card ≤ 1)
    (hqJ : q ∈ J) (hqH : q ∈ H) (hqB : q ∉ bareRow G u)
    (hwH : w ∈ H) (hwu : w ≠ u) (hwB : w ∉ bareRow G u) (hwJ : w ∉ J)
    (hwGrade : 10 ≤ bareDegree G w) :
    (bareDegree G w = 11 ∧ spokes G H w = 4) ∨
      (bareDegree G w = 10 ∧ (spokes G H w = 4 ∨ spokes G H w = 5)) := by
  have hProbe := rank_twelve_eleven_three_one_new_high_omitted_external_probe c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep hNew hwH hwu hwB hwJ
  obtain ⟨a, haBH, hwa, ha9, ha7⟩ := hProbe.1
  have haH := (mem_inter.mp haBH).2
  have hua := (mem_filter.mp (mem_inter.mp haBH).1).2
  have haw : Bare G a w := ⟨hwa.1.symm, fun ⟨z, haz, hwz⟩ => hwa.2 ⟨z, hwz, haz⟩⟩
  obtain ⟨T, hT3, hTind, hTsub, hContains, hGradeSum, hDef⟩ :=
    rank_twelve_eleven_three_nine_seven_forces_external_triple c hH hAlpha hSpokes
      huH hu11 hu3 haH hua ha9 ha7
  have hwT : w ∈ T := hContains w (mem_erase.mpr ⟨hwu, mem_inter.mpr
    ⟨mem_filter.mpr ⟨mem_univ _, haw⟩, hwH⟩⟩)
  have hOne := single_le_sum (s := T) (f := fun x => 7 - spokes G H x)
    (fun _ _ => Nat.zero_le _) hwT
  have hCap := rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes hwH
  have hs := hSpokes w hwH
  by_cases he : bareDegree G w = 11
  · have hs4 := rank_twelve_grade_eleven_spokes_le_four c hH hAlpha hSpokes hwH he
    left; constructor <;> omega
  · have hw10 : bareDegree G w = 10 := by omega
    have hs6 := rank_twelve_grade_ten_spokes_le_six c hH hAlpha hSpokes hwH hw10
    have hn6 : spokes G H w ≠ 6 := by
      intro he6
      exact rank_twelve_eleven_three_one_new_high_omitted_external_no_ten_six c hH hAlpha hSpokes
        huH hu11 hu3 hJ hStep hNew hqJ hqH hqB hwH hwu hwB hwJ hw10 he6
    right; constructor <;> omega

#print axioms rank_twelve_eleven_three_one_new_high_large_omission_profile
end Erdos151.Order67
