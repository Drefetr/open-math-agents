import Order67NineAnchorCrossCosts

/-! At order 23, two strengthened size-two cross bounds exclude effective sum fifty-one. -/
namespace Erdos151.Order67

open Finset

private def penalty (p : Nat) : Nat := if p = 1 ∨ p = 4 then 0 else 2

private theorem twenty_three_affine : ∀ (p : Fin 6) (q : Fin 3), p.val + q.val ≤ 5 →
    let p := p.val
    let q := q.val
    let c := max (nineAnchorConditionedCross 23 p q) (if p = 1 then q else 0)
    (7 * p + q + p % 2 ≤ 8 + c) ∧
    (20 * p + 3 * q ≤ 20 + 3 * max c (if p = 2 then 7 else 0)) ∧
    (20 * p + 3 * q + penalty p ≤ 20 + 3 * max c (if p = 2 then 8 else 0)) := by
  decide +kernel

theorem nine_anchor_twenty_three_fifty_one_budget {V : Type*} [DecidableEq V] {I : Finset V}
    (p q c : V → Nat) {e ord : Nat} (hSize : I.card = 9)
    (hPack : 19 ≤ ∑ a ∈ I, p a) (hOrd : 46 ≤ ord + ∑ a ∈ I, q a)
    (hBudget : 2 * e + ord + (∑ a ∈ I, c a) ≤ 299)
    (hOccupied : ∀ a ∈ I, p a + q a ≤ 5 ∧ q a ≤ 2)
    (hCross : ∀ a ∈ I, nineAnchorConditionedCross 23 (p a) (q a) ≤ c a)
    (hOne : ∀ a ∈ I, p a = 1 → q a ≤ c a)
    (hSeven : e ≤ 95 → ∀ a ∈ I, p a = 2 → 7 ≤ c a)
    (hEight : e ≤ 93 → ∀ a ∈ I, p a = 2 → 8 ≤ c a) : e ≤ 92 := by
  have hAffine (a : V) (ha : a ∈ I) := twenty_three_affine
    ⟨p a, by have h := (hOccupied a ha).1; omega⟩
    ⟨q a, by have h := (hOccupied a ha).2; omega⟩ (hOccupied a ha).1
  have hCost₀ (a : V) (ha : a ∈ I) :
      max (nineAnchorConditionedCross 23 (p a) (q a)) (if p a = 1 then q a else 0) ≤ c a := by
    apply max_le (hCross a ha)
    split
    · exact hOne a ha ‹p a = 1›
    · exact Nat.zero_le _
  have hFirst (a : V) (ha : a ∈ I) : 7 * p a + q a + p a % 2 ≤ 8 + c a :=
    (hAffine a ha).1.trans (Nat.add_le_add_left (hCost₀ a ha) _)
  have hBound1 := sum_le_sum hFirst
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hSize] at hBound1
  have hLimit95 : e ≤ 95 := by
    by_contra! hHigh
    have hExact : (∑ a ∈ I, p a) = 19 := by omega
    have hZero : (∑ a ∈ I, p a % 2) = 0 := by omega
    have hDouble (a : V) (ha : a ∈ I) : p a = 2 * (p a / 2) := by
      have h := (single_le_sum (f := fun b => p b % 2) (fun _ _ => Nat.zero_le _) ha)
      omega
    have hSum := sum_congr (rfl : I = I) hDouble
    simp only [← mul_sum, hExact] at hSum
    omega
  have hCost (boost : Nat) (hBoost : ∀ a ∈ I, p a = 2 → boost ≤ c a) (a : V) (ha : a ∈ I) :
      max (max (nineAnchorConditionedCross 23 (p a) (q a)) (if p a = 1 then q a else 0))
        (if p a = 2 then boost else 0) ≤ c a := by
    apply max_le (hCost₀ a ha)
    split
    · exact hBoost a ha ‹p a = 2›
    · exact Nat.zero_le _
  have hSecond (a : V) (ha : a ∈ I) : 20 * p a + 3 * q a ≤ 20 + 3 * c a :=
    (hAffine a ha).2.1.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hCost 7 (hSeven hLimit95) a ha)) _)
  have hBound2 := sum_le_sum hSecond
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hSize] at hBound2
  have hLimit93 : e ≤ 93 := by omega
  have hThird (a : V) (ha : a ∈ I) : 20 * p a + 3 * q a + penalty (p a) ≤ 20 + 3 * c a :=
    (hAffine a ha).2.2.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hCost 8 (hEight hLimit93) a ha)) _)
  have hBound3 := sum_le_sum hThird
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hSize] at hBound3
  by_contra! hHigh
  have hExact : (∑ a ∈ I, p a) = 19 := by omega
  have hPenalty : (∑ a ∈ I, penalty (p a)) ≤ 1 := by omega
  have hAllowed (a : V) (ha : a ∈ I) : p a = 1 + 3 * (p a / 3) := by
    have h := (single_le_sum (f := fun b => penalty (p b)) (fun _ _ => Nat.zero_le _) ha).trans hPenalty
    by_cases hp : p a = 1 ∨ p a = 4
    · rcases hp with hp | hp <;> simp [hp]
    · simp [penalty, hp] at h
  have hSum := sum_congr (rfl : I = I) hAllowed
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hSize, Nat.mul_one, hExact] at hSum
  omega

end Erdos151.Order67
