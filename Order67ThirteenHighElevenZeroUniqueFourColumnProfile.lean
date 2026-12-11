import Mathlib
import Order67ThirteenHighElevenZeroUniqueFourColumns

/-! The capped S-to-W crossing profile after the unique hub's spoke obstruction. -/
namespace Erdos151.Order67
open Finset

theorem rank_eleven_zero_unique_four_column_profile
    {α : Type*} [DecidableEq α] (S W : Finset α) (b d : α → ℕ) (δ : ℕ)
    (hBsum : (∑ s ∈ S, b s) ≤ 64)
    (hDelta : δ ≤ 3)
    (hDemand : 7 + δ ≤ ∑ w ∈ W, min (d w) 2)
    (hCut : (∑ s ∈ S, b s) = 56 - δ + ∑ w ∈ W, d w) :
    (∀ w ∈ W, d w ≤ 3) ∧ (W.filter (fun w => 3 ≤ d w)).card ≤ 1 ∧
      (∑ w ∈ W, d w) ≤ 8 + δ := by
  have hTotal : (∑ w ∈ W, d w) ≤ 8 + δ := by omega
  have hColumns := capped_column_surplus_at_most_one W d δ hDemand hTotal
  exact ⟨hColumns.1, hColumns.2, hTotal⟩

#print axioms rank_eleven_zero_unique_four_column_profile
end Erdos151.Order67