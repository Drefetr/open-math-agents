import Order67ThirteenHighTenSevenGradeEightPure

/-!
# Thirteen highs at independence ten: the eight-slot capacity count

For a `(7,8)` seven-spoke high `v` with sole high bare mate `u`, put
`A = C_v + u`.  At each of the eight anchors of `A` let `L` and `U` be the numbers
of low and high ordinary private vertices.  The reference records the capacities

* `L ≤ 2`;
* `L = 2` forces `U = 0` (a full low fiber admits no high outsider);
* `L = 1` forces `U ≤ 2` (a singleton holds at most two high outsiders);
* `L = 0` forces `U ≤ 5` (an empty slot holds at most five high outsiders).

This module proves the resulting pure count: if at least twelve low privates are
present, then the total number of privates is at most `22`.
-/

namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph

/-- Finite capacity bound at eight anchors. -/
theorem thirteen_ten_eight_slot_bound {ι : Type*} (A : Finset ι)
    (L U : ι → ℕ) (hcard : A.card = 8)
    (hL : ∀ i ∈ A, L i ≤ 2)
    (hU0 : ∀ i ∈ A, L i = 2 → U i = 0)
    (hU1 : ∀ i ∈ A, L i = 1 → U i ≤ 2)
    (hU5 : ∀ i ∈ A, L i = 0 → U i ≤ 5)
    (hlow : 12 ≤ ∑ i ∈ A, L i) :
    ∑ i ∈ A, (L i + U i) ≤ 22 := by
  classical
  let e := (A.filter (fun i => L i = 0)).card
  let o := (A.filter (fun i => L i = 1)).card
  have hind0 : (∑ i ∈ A, (if L i = 0 then 1 else 0)) = e := by
    rw [← Finset.sum_filter]
    simp [e]
  have hind1 : (∑ i ∈ A, (if L i = 1 then 1 else 0)) = o := by
    rw [← Finset.sum_filter]
    simp [o]
  have hTerm (i : ι) (hi : i ∈ A) :
      L i + 2 * (if L i = 0 then 1 else 0) + (if L i = 1 then 1 else 0) = 2 := by
    by_cases h0 : L i = 0
    · simp [h0]
    by_cases h1 : L i = 1
    · simp [h1]
    · have h2 : L i = 2 := by
        have := hL i hi
        omega
      simp [h2]
  have hLowEq : (∑ i ∈ A, L i) + 2 * e + o = 16 := by
    have hSum : (∑ i ∈ A, (L i + 2 * (if L i = 0 then 1 else 0) +
        (if L i = 1 then 1 else 0))) = 16 := by
      rw [sum_congr rfl hTerm]
      simp [hcard]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hind0, hind1] at hSum
    exact hSum
  have he : e ≤ 2 := by omega
  have hUpper (i : ι) (hi : i ∈ A) :
      L i + U i ≤ 2 + 3 * (if L i = 0 then 1 else 0) + (if L i = 1 then 1 else 0) := by
    by_cases h0 : L i = 0
    · have := hU5 i hi h0
      rw [h0]; simp; omega
    by_cases h1 : L i = 1
    · have := hU1 i hi h1
      rw [h1]; simp; omega
    · have h2 : L i = 2 := by
        have := hL i hi
        omega
      have := hU0 i hi h2
      rw [h2]; simp; omega
  have hSumU := sum_le_sum (s := A) hUpper
  have hLHS : (∑ i ∈ A, (L i + U i)) = (∑ i ∈ A, L i) + ∑ i ∈ A, U i :=
    Finset.sum_add_distrib
  have hRHS : (∑ i ∈ A, (2 + 3 * (if L i = 0 then 1 else 0) +
      (if L i = 1 then 1 else 0))) = 16 + 3 * e + o := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [Finset.sum_const, smul_eq_mul, hcard]
    rw [← Finset.mul_sum, hind0, hind1]
  rw [hLHS, hRHS] at hSumU
  omega

#print axioms thirteen_ten_eight_slot_bound

end Erdos151.Order67.ElevenHighThirteen
