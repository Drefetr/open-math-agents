import Order67ThirteenHighTenSelectedMateDeltaFiveRaw73RemainingExcessRound4
/-! A two-unit excess budget admits at most one outsider with four contacts. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {I E : Finset (Fin 67)}
open Classical in
theorem thirteen_ten_excess_two_at_most_one_four_round4
    (hBudget : (∑ t ∈ E, (bareContacts G I t - 2)) ≤ 2)
    {a b : Fin 67} (ha : a ∈ E) (hb : b ∈ E)
    (ha4 : 4 ≤ bareContacts G I a) (hb4 : 4 ≤ bareContacts G I b) : a = b := by
  by_contra hne
  have hsub : ({a,b} : Finset (Fin 67)) ⊆ E := by
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl | rfl <;> assumption
  have hh := sum_le_sum_of_subset_of_nonneg (f := fun t => bareContacts G I t - 2)
    hsub (fun _ _ _ => Nat.zero_le _)
  have hPair : (∑ t ∈ ({a,b} : Finset (Fin 67)), (bareContacts G I t - 2)) =
      (bareContacts G I a - 2) + (bareContacts G I b - 2) := by
    rw [sum_insert (by simp [hne]),sum_singleton]
  omega
#print axioms thirteen_ten_excess_two_at_most_one_four_round4
end
end Erdos151.Order67.ElevenHighThirteen
