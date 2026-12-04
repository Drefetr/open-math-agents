import Order67NineAnchorCrossCosts

/-! The strengthened private-group budget bounds an order-twenty residue by 64 edges. -/
namespace Erdos151.Order67

open Finset

private def twentyPenalty (p : Nat) : Nat := if p = 1 ∨ p = 4 then 0 else 2

private theorem twenty_affine : ∀ (p : Fin 6) (q : Fin 3), p.val + q.val ≤ 5 →
    let c := nineAnchorConditionedCross 20 p.val q.val
    (7 * p.val + q.val ≤ 11 + c) ∧
    (13 * p.val + 2 * q.val ≤ 18 + 2 * max c (if p.val = 2 then 4 else 0)) ∧
    (19 * p.val + 3 * q.val + twentyPenalty p.val ≤ 25 + 3 * max c (if p.val = 2 then 6 else 0)) := by
  decide +kernel

theorem nine_anchor_twenty_edge_cap {V : Type*} [DecidableEq V] {I : Finset V}
    (p q c : V → Nat) {e ord : Nat} (hSize : I.card = 9)
    (hPack : 26 ≤ ∑ a ∈ I, p a) (hOrd : 40 ≤ ord + ∑ a ∈ I, q a)
    (hBudget : 2 * e + ord + (∑ a ∈ I, c a) ≤ 260)
    (hOccupied : ∀ a ∈ I, p a + q a ≤ 5 ∧ q a ≤ 2)
    (hCross : ∀ a ∈ I, nineAnchorConditionedCross 20 (p a) (q a) ≤ c a)
    (hFour : e ≤ 68 → ∀ a ∈ I, p a = 2 → 4 ≤ c a)
    (hSix : e ≤ 66 → ∀ a ∈ I, p a = 2 → 6 ≤ c a) : e ≤ 64 := by
  have hAffine (a : V) (ha : a ∈ I) := twenty_affine
    ⟨p a, by have h := (hOccupied a ha).1; omega⟩
    ⟨q a, by have h := (hOccupied a ha).2; omega⟩ (hOccupied a ha).1
  have hFirst (a : V) (ha : a ∈ I) : 7 * p a + q a ≤ 11 + c a :=
    (hAffine a ha).1.trans (Nat.add_le_add_left (hCross a ha) _)
  have hBound1 := sum_le_sum hFirst
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hSize] at hBound1
  have hLimit1 : e ≤ 68 := by omega
  have hCost (boost : Nat) (hBoost : ∀ a ∈ I, p a = 2 → boost ≤ c a) (a : V) (ha : a ∈ I) :
      max (nineAnchorConditionedCross 20 (p a) (q a)) (if p a = 2 then boost else 0) ≤ c a := by
    apply max_le (hCross a ha)
    split
    · exact hBoost a ha ‹p a = 2›
    · exact Nat.zero_le _
  have hSecond (a : V) (ha : a ∈ I) : 13 * p a + 2 * q a ≤ 18 + 2 * c a :=
    (hAffine a ha).2.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hCost 4 (hFour hLimit1) a ha)) _)
  have hBound2 := sum_le_sum hSecond
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hSize] at hBound2
  have hLimit2 : e ≤ 66 := by omega
  have hThird (a : V) (ha : a ∈ I) : 19 * p a + 3 * q a + twentyPenalty (p a) ≤ 25 + 3 * c a :=
    (hAffine a ha).2.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hCost 6 (hSix hLimit2) a ha)) _)
  have hBound3 := sum_le_sum hThird
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hSize] at hBound3
  by_contra! hHigh
  have hExact : (∑ a ∈ I, p a) = 26 := by omega
  have hPenalty : (∑ a ∈ I, twentyPenalty (p a)) ≤ 1 := by omega
  have hAllowed (a : V) (ha : a ∈ I) : p a = 1 + 3 * (p a / 3) := by
    have hPen := (single_le_sum (f := fun b => twentyPenalty (p b)) (fun _ _ => Nat.zero_le _) ha).trans hPenalty
    by_cases hp : p a = 1 ∨ p a = 4
    · rcases hp with hp | hp <;> simp [hp]
    · simp [twentyPenalty, hp] at hPen
  have hSum := sum_congr (rfl : I = I) hAllowed
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hSize, Nat.mul_one] at hSum
  change (∑ a ∈ I, p a) = 9 + 3 * (∑ a ∈ I, p a / 3) at hSum
  rw [hExact] at hSum
  omega

end Erdos151.Order67
