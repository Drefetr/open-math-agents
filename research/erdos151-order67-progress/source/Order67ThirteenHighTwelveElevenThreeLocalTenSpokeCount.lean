import Order67ThirteenHighTwelveElevenThreeLocalTenSpokeNoD

/-! At most two grade-ten old highs at an (11,3) hub. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_eleven_three_at_most_two_ten_old_highs
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3) :
    ((bareRow G u ∩ H).filter fun x => bareDegree G x = 10).card ≤ 2 := by
  let S := bareRow G u ∩ H
  let D := S.filter fun x => bareDegree G x = 10
  have hBudget := rank_twelve_eleven_three_local_row_budget c hH hAlpha hSpokes huH hu11 hu3
  change (∑ x ∈ S, (7 - spokes G H x)) ≤ 4 ∧ _ at hBudget
  have hEach : ∀ x ∈ S, (if x ∈ D then 2 else 0) ≤ 7 - spokes G H x := by
    intro x hx
    by_cases hxD : x ∈ D
    · have hx10 := (mem_filter.mp hxD).2
      have hh := rank_twelve_eleven_three_ten_old_high_forces_external_independent c hH hAlpha hSpokes
        huH hu11 hu3 hx hx10
      simp only [hxD, ite_true]
      omega
    · simp [hxD]
  have hh := sum_le_sum hEach
  rw [← sum_filter] at hh
  simp only [sum_const, smul_eq_mul] at hh
  have he : S.filter (· ∈ D) = D := by
    ext x
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨(mem_filter.mp h).1, h⟩⟩
  rw [he] at hh
  change D.card ≤ 2
  omega

#print axioms rank_twelve_eleven_three_at_most_two_ten_old_highs
end Erdos151.Order67
