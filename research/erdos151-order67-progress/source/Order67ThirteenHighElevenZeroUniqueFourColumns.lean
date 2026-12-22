import Mathlib

/-! A one-unit surplus over capped column capacity. -/
namespace Erdos151.Order67
open Finset

theorem capped_column_surplus_at_most_one
    {α : Type*} [DecidableEq α] (W : Finset α) (d : α → ℕ) (δ : ℕ)
    (hDemand : 7 + δ ≤ ∑ w ∈ W, min (d w) 2)
    (hTotal : (∑ w ∈ W, d w) ≤ 8 + δ) :
    (∀ w ∈ W, d w ≤ 3) ∧ (W.filter (fun w => 3 ≤ d w)).card ≤ 1 := by
  let gap : α → ℕ := fun w => d w - min (d w) 2
  have hDecomp : (∑ w ∈ W, d w) = (∑ w ∈ W, min (d w) 2) + (∑ w ∈ W, gap w) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro w hw
    simp only [gap]
    omega
  have hGap : (∑ w ∈ W, gap w) ≤ 1 := by omega
  have hPoint (w : α) (hw : w ∈ W) : d w ≤ 3 := by
    have hSingle := single_le_sum (s := W) (f := gap) (fun _ _ => Nat.zero_le _) hw
    have hBound : gap w ≤ 1 := hSingle.trans hGap
    simp only [gap] at hBound
    omega
  let T := W.filter (fun w => 3 ≤ d w)
  have hTlow : T.card ≤ ∑ w ∈ T, gap w := by
    calc
      T.card = ∑ _w ∈ T, (1 : ℕ) := by simp
      _ ≤ ∑ w ∈ T, gap w := by
        apply sum_le_sum
        intro w hw
        simp only [T, mem_filter] at hw
        simp only [gap]
        omega
  have hTsub : T ⊆ W := filter_subset _ _
  have hTupper : (∑ w ∈ T, gap w) ≤ ∑ w ∈ W, gap w :=
    sum_le_sum_of_subset_of_nonneg hTsub (fun _ _ _ => Nat.zero_le _)
  constructor
  · exact hPoint
  · exact hTlow.trans (hTupper.trans hGap)

#print axioms capped_column_surplus_at_most_one
end Erdos151.Order67
