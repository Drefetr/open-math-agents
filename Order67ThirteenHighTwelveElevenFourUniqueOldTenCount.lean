import Order67ThirteenHighTwelveElevenFourUniqueNoOldD

/-! A unique (11,4) hub has at most one old grade-ten high. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_eleven_four_unique_hub_at_most_one_old_ten
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu4 : spokes G H u = 4)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10) :
    ((bareRow G u ∩ H).filter (fun x => bareDegree G x = 10)).card ≤ 1 := by
  let S := bareRow G u ∩ H
  let T := S.filter (fun x => bareDegree G x = 10)
  have hDelta := (rank_twelve_eleven_four_local_row_budget c hH hAlpha hSpokes huH hu11 hu4).1
  change (∑ x ∈ S, (7 - spokes G H x)) ≤ 3 at hDelta
  have hEach : ∀ x ∈ T, 2 ≤ 7 - spokes G H x := by
    intro x hx
    have hxS := (mem_filter.mp hx).1
    have hx10 := (mem_filter.mp hx).2
    have hxH := (mem_inter.mp hxS).2
    have hux := (mem_filter.mp (mem_inter.mp hxS).1).2
    have hs := rank_twelve_grade_ten_spokes_le_six c hH hAlpha hSpokes hxH hx10
    have hn : spokes G H x ≠ 6 := fun he =>
      rank_twelve_eleven_four_unique_hub_no_old_ten_six c hH hAlpha hSpokes
        huH hu11 hu4 hUnique hxH hux hx10 he
    omega
  have hh := sum_le_sum hEach
  rw [sum_const, smul_eq_mul] at hh
  have hDom := sum_le_sum_of_subset_of_nonneg (s := T) (t := S)
    (f := fun x => 7 - spokes G H x) (filter_subset _ _) (by intros; omega)
  change T.card ≤ 1
  omega

#print axioms rank_twelve_eleven_four_unique_hub_at_most_one_old_ten
end Erdos151.Order67
