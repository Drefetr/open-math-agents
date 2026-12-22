import Mathlib

/-! A sharp weighted excess estimate for low vertices of bare degree at most five. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset

open Classical in
theorem weighted_excess_le_twenty_three {ι : Type*} (L : Finset ι) (d : ι → ℕ)
    (hCap : ∀ y ∈ L, d y ≤ 5) (hExcess : ∑ y ∈ L, (d y - 2) ≤ 5) :
    ∑ y ∈ L, d y * (d y - 2) ≤ 23 := by
  let F := L.filter (fun y => d y = 5)
  have hFSubset : F ⊆ L := filter_subset _ _
  have hFBound : F.card ≤ 1 := by
    have hSub := sum_le_sum_of_subset_of_nonneg hFSubset
      (f := fun y => d y - 2) (fun _ _ _ => Nat.zero_le _)
    have hExact : ∑ y ∈ F, (d y - 2) = F.card * 3 := by
      calc
        _ = ∑ _y ∈ F, (3 : ℕ) := sum_congr rfl fun y hy => by
          rw [(mem_filter.mp hy).2]
        _ = _ := by simp
    rw [hExact] at hSub
    omega
  have hPoint (y : ι) (hy : y ∈ L) :
      d y * (d y - 2) ≤ 4 * (d y - 2) + (if d y = 5 then 3 else 0) := by
    by_cases h : d y = 5
    · simp [h]
    · rw [if_neg h, add_zero]
      exact Nat.mul_le_mul_right _ (by have := hCap y hy; omega)
  have hSum := sum_le_sum hPoint
  rw [sum_add_distrib, ← mul_sum, ← sum_filter] at hSum
  change _ ≤ 4 * (∑ y ∈ L, (d y - 2)) + ∑ _y ∈ F, (3 : ℕ) at hSum
  rw [sum_const, smul_eq_mul] at hSum
  omega

#print axioms weighted_excess_le_twenty_three

open Classical in
theorem sum_spoke_excess_le_weighted {ι κ : Type*}
    (M : Finset ι) (L : Finset κ) (spoke : ι → κ → Prop) (d : κ → ℕ)
    (hCap : ∀ y ∈ L, (M.filter (fun u => spoke u y)).card ≤ d y) :
    (∑ u ∈ M, ∑ y ∈ L.filter (spoke u), (d y - 2)) ≤
      ∑ y ∈ L, d y * (d y - 2) := by
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro y hy
  rw [← sum_filter, sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (hCap y hy)

#print axioms sum_spoke_excess_le_weighted

open Classical in
theorem card_le_three_mul_excess_of_spoke_witness {ι κ : Type*}
    (M : Finset ι) (L : Finset κ) (spoke : ι → κ → Prop) (d : κ → ℕ)
    (hCap : ∀ y ∈ L, (M.filter (fun u => spoke u y)).card ≤ d y)
    (hWitness : ∀ u ∈ M, ∃ y ∈ L, spoke u y ∧ 3 ≤ d y) :
    M.card ≤ 3 * (∑ y ∈ L, (d y - 2)) := by
  have hEach (u : ι) (hu : u ∈ M) :
      1 ≤ ∑ y ∈ L, (if spoke u y ∧ 3 ≤ d y then 1 else 0 : ℕ) := by
    obtain ⟨y, hy, huy, hd⟩ := hWitness u hu
    have hOne := single_le_sum
      (f := fun y => if spoke u y ∧ 3 ≤ d y then (1 : ℕ) else 0)
      (fun _ _ => Nat.zero_le _) hy
    simpa [huy, hd] using hOne
  have hSum := sum_le_sum hEach
  rw [sum_const, smul_eq_mul, mul_one, sum_comm] at hSum
  have hBound : (∑ y ∈ L, ∑ u ∈ M, (if spoke u y ∧ 3 ≤ d y then 1 else 0 : ℕ)) ≤
      ∑ y ∈ L, 3 * (d y - 2) := by
    apply sum_le_sum
    intro y hy
    by_cases hd : 3 ≤ d y
    · simp only [hd, and_true]
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      exact (hCap y hy).trans (by omega)
    · simp [hd]
  rw [← mul_sum] at hBound
  exact hSum.trans hBound

#print axioms card_le_three_mul_excess_of_spoke_witness

end Erdos151.Order67.ThirteenHighThirteen