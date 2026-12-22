import Order67ThirteenHighTwelveElevenThreeLocalUniqueNoOldTen

/-! A unique hub has at least four old highs of grade nine. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_eleven_three_unique_hub_four_old_nines
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10) :
    4 ≤ ((bareRow G u ∩ H).filter (fun x => bareDegree G x = 9)).card := by
  let S := bareRow G u ∩ H
  have hS8 : S.card = 8 := by
    have hc := (bare_row_cut (G := G) (H := H) u).1
    change S.card + spokes G H u = bareDegree G u at hc
    omega
  have hGrade : ∀ x ∈ S, bareDegree G x ≤ 9 := by
    intro x hx
    have hxu := (mem_filter.mp (mem_inter.mp hx).1).2.1.ne.symm
    have hCap := hUnique x (mem_inter.mp hx).2 hxu
    have hn : bareDegree G x ≠ 10 := fun he => rank_twelve_eleven_three_unique_hub_no_old_ten
      c hH hAlpha hSpokes huH hu11 hu3 hUnique hx he
    omega
  have hSum := (rank_twelve_eleven_three_local_row_budget c hH hAlpha hSpokes huH hu11 hu3).2.1
  change 68 ≤ ∑ x ∈ S, bareDegree G x at hSum
  have hEach : ∀ x ∈ S, bareDegree G x ≤ 8 + (if bareDegree G x = 9 then 1 else 0) := by
    intro x hx
    have hc := hGrade x hx
    split <;> omega
  have hUpper := sum_le_sum hEach
  rw [sum_add_distrib, sum_const, smul_eq_mul, hS8] at hUpper
  have hIndicator : (∑ x ∈ S, if bareDegree G x = 9 then 1 else 0) =
      (S.filter (fun x => bareDegree G x = 9)).card := by
    rw [← sum_filter]
    simp
  rw [hIndicator] at hUpper
  change 4 ≤ (S.filter (fun x => bareDegree G x = 9)).card
  omega

#print axioms rank_twelve_eleven_three_unique_hub_four_old_nines
end Erdos151.Order67
