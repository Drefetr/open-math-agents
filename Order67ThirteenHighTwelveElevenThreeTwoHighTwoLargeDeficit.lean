import Order67ThirteenHighTwelveElevenThreeTwoHighNoD

/-! A (9,7) probe cannot select two large external highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_eleven_three_two_high_large_external_deficit_at_least_two
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G u) J)
    (hwW : w ∈ (H \ bareRow G u).erase u) (hwGrade : 10 ≤ bareDegree G w) :
    2 ≤ 7 - spokes G H w := by
  have hwH := (mem_sdiff.mp (mem_of_mem_erase hwW)).1
  have hCap := rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes hwH
  have hs := hSpokes w hwH
  by_cases he11 : bareDegree G w = 11
  · have hh := rank_twelve_grade_eleven_spokes_le_four c hH hAlpha hSpokes hwH he11
    omega
  · have he10 : bareDegree G w = 10 := by omega
    have hs6 := rank_twelve_grade_ten_spokes_le_six c hH hAlpha hSpokes hwH he10
    have hn6 : spokes G H w ≠ 6 := fun he6 =>
      rank_twelve_eleven_three_two_new_high_no_external_ten_six c hH hAlpha hSpokes
        huH hu11 hu3 hJ hStep hwW he10 he6
    omega

open Classical in
theorem rank_twelve_eleven_three_two_high_probe_not_two_large
    {G : SimpleGraph (Fin 67)} {H J T : Finset (Fin 67)} {u w x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G u) J)
    (hwW : w ∈ (H \ bareRow G u).erase u) (hwGrade : 10 ≤ bareDegree G w)
    (hxW : x ∈ (H \ bareRow G u).erase u) (hxGrade : 10 ≤ bareDegree G x)
    (hTdef : (∑ y ∈ T, (7 - spokes G H y)) ≤ 3)
    (hwT : w ∈ T) (hwx : w ≠ x) : x ∉ T := by
  intro hxT
  have hw := rank_twelve_eleven_three_two_high_large_external_deficit_at_least_two c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep hwW hwGrade
  have hx := rank_twelve_eleven_three_two_high_large_external_deficit_at_least_two c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep hxW hxGrade
  have hSub : ({w,x} : Finset (Fin 67)) ⊆ T := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl <;> assumption
  have hh := sum_le_sum_of_subset_of_nonneg (s := ({w,x} : Finset (Fin 67))) (t := T)
    (f := fun y => 7 - spokes G H y) hSub (fun _ _ _ => Nat.zero_le _)
  simp [hwx] at hh
  omega

#print axioms rank_twelve_eleven_three_two_high_probe_not_two_large
end Erdos151.Order67
