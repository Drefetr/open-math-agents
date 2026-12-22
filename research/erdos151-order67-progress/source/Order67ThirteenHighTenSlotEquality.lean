import Order67ThirteenHighTenSevenGradeEightPrivate

/-! Equality in the private-fiber capacity bound with twelve low outsiders. -/

namespace Erdos151.Order67.ElevenHighThirteen

open Finset

open Classical in
theorem thirteen_ten_twelve_private_lows_slot_equality {ι : Type*}
    (A : Finset ι) (L U : ι → ℕ) (hA : A.card = 8)
    (hL : ∀ i ∈ A, L i ≤ 2)
    (hU0 : ∀ i ∈ A, L i = 2 → U i = 0)
    (hU1 : ∀ i ∈ A, L i = 1 → U i ≤ 2)
    (hU5 : ∀ i ∈ A, L i = 0 → U i ≤ 5)
    (hLow : 12 ≤ ∑ i ∈ A, L i)
    (hPrivate : 22 ≤ (∑ i ∈ A, L i) + (∑ i ∈ A, U i)) :
    (∑ i ∈ A, L i) = 12 ∧ (A.filter (fun i => L i = 0)).card = 2 ∧
      ∀ i ∈ A, U i = if L i = 0 then 5 else 0 := by
  let e := (A.filter (fun i => L i = 0)).card
  let o := (A.filter (fun i => L i = 1)).card
  have hE : (∑ i ∈ A, (if L i = 0 then 1 else 0 : ℕ)) = e := by
    rw [← sum_filter]
    simp [e]
  have hO : (∑ i ∈ A, (if L i = 1 then 1 else 0 : ℕ)) = o := by
    rw [← sum_filter]
    simp [o]
  have hCost (i : ι) (hi : i ∈ A) :
      L i + 2 * (if L i = 0 then 1 else 0) + (if L i = 1 then 1 else 0) = 2 := by
    have := hL i hi
    by_cases h0 : L i = 0
    · simp [h0]
    by_cases h1 : L i = 1
    · simp [h1]
    have h2 : L i = 2 := by omega
    simp [h2]
  have hBalance := sum_congr rfl hCost
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hE, hO,
    sum_const, smul_eq_mul, hA] at hBalance
  let C (i : ι) := 5 * (if L i = 0 then 1 else 0) + 2 * (if L i = 1 then 1 else 0)
  have hEach (i : ι) (hi : i ∈ A) : U i ≤ C i := by
    by_cases h0 : L i = 0
    · simpa [C, h0] using hU5 i hi h0
    by_cases h1 : L i = 1
    · simpa [C, h0, h1] using hU1 i hi h1
    have h2 : L i = 2 := by have := hL i hi; omega
    simp [C, h2, hU0 i hi h2]
  have hTotal : ∑ i ∈ A, C i = 5 * e + 2 * o := by
    unfold C
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hE, hO]
  have hUpper := sum_le_sum hEach
  rw [hTotal] at hUpper
  have he : e = 2 := by omega
  have ho : o = 0 := by omega
  have hExact : ∑ i ∈ A, U i = ∑ i ∈ A, C i := by rw [hTotal]; omega
  refine ⟨by omega, he, ?_⟩
  intro i hi
  have hEq : U i = C i := by
    have hMono := sum_le_sum (s := A.erase i) (fun j hj => hEach j (mem_of_mem_erase hj))
    have hCutU := sum_erase_add A U hi
    have hCutC := sum_erase_add A C hi
    have hiCap := hEach i hi
    omega
  have hNoOne : L i ≠ 1 := by
    intro h
    have : 0 < o := card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, h⟩⟩
    omega
  by_cases h0 : L i = 0 <;> simp [hEq, C, h0, hNoOne]

#print axioms thirteen_ten_twelve_private_lows_slot_equality

end Erdos151.Order67.ElevenHighThirteen