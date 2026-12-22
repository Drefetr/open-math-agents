import Order67NineAnchorCrossCosts
import Order67NineAnchorLinkCaps

/-! Three successive edge caps for a sparse eighteen-vertex residue. -/
namespace Erdos151.Order67

open Finset

private theorem eighteen_affine : ∀ (p : Fin 6) (q : Fin 3), p.val + q.val ≤ 5 →
    let c := nineAnchorConditionedCross 18 p.val q.val
    let D := 2 * q.val + nineAnchorRemainderCap (p.val + q.val)
    (7 * p.val + q.val ≤ 13 + c) ∧
    (14 * p.val + 2 * q.val + D ≤ 28 + 2 * max c (if p.val = 2 then 4 else 0)) ∧
    (41 * p.val + 6 * q.val + 3 * D ≤ 80 + 6 * max c (if p.val = 2 then 5 else 0)) := by
  decide +kernel

theorem nine_anchor_eighteen_edge_cap {V : Type*} [DecidableEq V] {I : Finset V}
    (p q s c : V → Nat) {e ord : Nat} (hSize : I.card = 9)
    (hPack : 30 ≤ ∑ a ∈ I, p a) (hOrd : 36 ≤ ord + ∑ a ∈ I, q a)
    (hLinks : 36 ≤ (∑ a ∈ I, s a) + (∑ a ∈ I, q a))
    (hBudget : 2 * e + ord + (∑ a ∈ I, c a) ≤ 234)
    (hOccupied : ∀ a ∈ I, p a + q a ≤ 5 ∧ q a ≤ 2 ∧ s a ≤ q a + nineAnchorRemainderCap (p a + q a))
    (hCross : ∀ a ∈ I, nineAnchorConditionedCross 18 (p a) (q a) ≤ c a)
    (hFour : e ≤ 52 → ∀ a ∈ I, p a = 2 → 4 ≤ c a)
    (hFive : e ≤ 48 → ∀ a ∈ I, p a = 2 → 5 ≤ c a) : e ≤ 47 := by
  have hAffine (a : V) (ha : a ∈ I) := eighteen_affine
    ⟨p a, by have h := (hOccupied a ha).1; omega⟩
    ⟨q a, by have h := (hOccupied a ha).2.1; omega⟩ (hOccupied a ha).1
  have hFirst (a : V) (ha : a ∈ I) : 7 * p a + q a ≤ 13 + c a :=
    (hAffine a ha).1.trans (Nat.add_le_add_left (hCross a ha) _)
  have hBound1 := sum_le_sum hFirst
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hSize] at hBound1
  have hLimit1 : e ≤ 52 := by omega
  have hCost (boost : Nat) (hBoost : ∀ a ∈ I, p a = 2 → boost ≤ c a) (a : V) (ha : a ∈ I) :
      max (nineAnchorConditionedCross 18 (p a) (q a)) (if p a = 2 then boost else 0) ≤ c a := by
    apply max_le (hCross a ha)
    split
    · exact hBoost a ha ‹p a = 2›
    · exact Nat.zero_le _
  have hSecond (a : V) (ha : a ∈ I) : 14 * p a + 2 * q a + (s a + q a) ≤ 28 + 2 * c a := by
    have h := (hAffine a ha).2.1
    change 14 * p a + 2 * q a + (2 * q a + nineAnchorRemainderCap (p a + q a)) ≤
      28 + 2 * max (nineAnchorConditionedCross 18 (p a) (q a)) (if p a = 2 then 4 else 0) at h
    have hs := (hOccupied a ha).2.2
    have hc := hCost 4 (hFour hLimit1) a ha
    omega
  have hBound2 := sum_le_sum hSecond
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hSize] at hBound2
  have hLimit2 : e ≤ 48 := by omega
  have hThird (a : V) (ha : a ∈ I) : 41 * p a + 6 * q a + 3 * (s a + q a) ≤ 80 + 6 * c a := by
    have h := (hAffine a ha).2.2
    change 41 * p a + 6 * q a + 3 * (2 * q a + nineAnchorRemainderCap (p a + q a)) ≤
      80 + 6 * max (nineAnchorConditionedCross 18 (p a) (q a)) (if p a = 2 then 5 else 0) at h
    have hs := (hOccupied a ha).2.2
    have hc := hCost 5 (hFive hLimit2) a ha
    omega
  have hBound3 := sum_le_sum hThird
  simp only [Nat.mul_add, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hSize] at hBound3
  omega

end Erdos151.Order67
