import Mathlib.Tactic

/-! Equality in the low-private and high-holder count for an eight-set. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset

open Classical in
theorem six_isolated_holder_fibres_tight {V : Type*} {C : Finset V}
    (hC : C.card = 8) (low high : V → ℕ)
    (hHigh : ∑ a ∈ C, high a ≤ 12)
    (hTotal : 20 ≤ (∑ a ∈ C, low a) + ∑ a ∈ C, high a)
    (hSlots : ∀ a ∈ C, high a ≤ 3 ∧ low a + high a ≤ 2 + (if high a = 3 then 1 else 0)) :
    let Z := C.filter (fun a => high a = 3)
    Z.card = 4 ∧ (∑ a ∈ C, high a) = 12 ∧
      (∀ a ∈ C, high a = 0 ∨ high a = 3) := by
  intro Z
  have hZ : Z ⊆ C := filter_subset _ _
  have hBySlot := sum_le_sum (fun a ha => (hSlots a ha).2)
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,hC,← sum_filter,
    sum_const,smul_eq_mul,mul_one] at hBySlot
  change (∑ a ∈ C, low a) + (∑ a ∈ C, high a) ≤ 8 * 2 + Z.card at hBySlot
  have hThree : (∑ a ∈ Z, high a) = 3 * Z.card := by
    calc
      _ = ∑ a ∈ Z, (3 : ℕ) := sum_congr rfl fun a ha => (mem_filter.mp ha).2
      _ = _ := by simp [Nat.mul_comm]
  have hLe := sum_le_sum_of_subset_of_nonneg hZ (f := high) (fun _ _ _ => Nat.zero_le _)
  have hFour : Z.card = 4 := by omega
  have hEq : (∑ a ∈ C, high a) = 12 := by omega
  refine ⟨hFour,hEq,?_⟩
  intro a ha
  by_cases haZ : a ∈ Z
  · exact Or.inr (mem_filter.mp haZ).2
  · have hSplit := sum_sdiff (f := high) hZ
    have haOut := mem_sdiff.mpr ⟨ha,haZ⟩
    have hOne := single_le_sum (s := C \ Z) (f := high) (fun _ _ => Nat.zero_le _) haOut
    exact Or.inl (by omega)

#print axioms six_isolated_holder_fibres_tight
end Erdos151.Order67.ThirteenHighThirteen
