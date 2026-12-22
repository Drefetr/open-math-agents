import Order67NineAnchorCrossCosts
import Order67NineAnchorLinkCaps

/-! Additional edge caps for an order-nineteen residue. -/
namespace Erdos151.Order67

open Finset

private theorem nineteen_affine : ∀ (p : Fin 6) (q : Fin 3), p.val + q.val ≤ 5 →
    let c := nineAnchorConditionedCross 19 p.val q.val
    (7 * p.val + q.val ≤ 12 + c) ∧
    (13 * p.val + 2 * q.val + 4 ≤ 24 + 2 * max c (if p.val = 2 then 3 else 0)) ∧
    (6 * p.val + q.val ≤ 8 + max c (if p.val = 2 then 4 else 0)) := by
  decide +kernel

theorem nine_anchor_nineteen_edge_caps {V : Type*} [DecidableEq V] {I : Finset V}
    (p q c : V → Nat) {e ord : Nat} (hSize : I.card = 9)
    (hPack : 27 ≤ ∑ a ∈ I, p a) (hOrd : 38 ≤ ord + ∑ a ∈ I, q a)
    (hBudget : 2 * e + ord + (∑ a ∈ I, c a) ≤ 247)
    (hOccupied : ∀ a ∈ I, p a + q a ≤ 5 ∧ q a ≤ 2)
    (hCross : ∀ a ∈ I, nineAnchorConditionedCross 19 (p a) (q a) ≤ c a)
    (hThree : e ≤ 64 → ∀ a ∈ I, p a = 2 → 3 ≤ c a)
    (hFour : e ≤ 58 → ∀ a ∈ I, p a = 2 → 4 ≤ c a) :
    e ≤ 61 ∧ (28 ≤ ∑ a ∈ I, p a → e ≤ 56) := by
  have hAffine (a : V) (ha : a ∈ I) := nineteen_affine
    ⟨p a, by have h := (hOccupied a ha).1; omega⟩
    ⟨q a, by have h := (hOccupied a ha).2; omega⟩ (hOccupied a ha).1
  have hFirst (a : V) (ha : a ∈ I) : 7 * p a + q a ≤ 12 + c a :=
    (hAffine a ha).1.trans (Nat.add_le_add_left (hCross a ha) _)
  have hBound1 := sum_le_sum hFirst
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hSize] at hBound1
  have hLimit1 : e ≤ 64 := by omega
  have hSecond (a : V) (ha : a ∈ I) : 13 * p a + 2 * q a + 4 ≤ 24 + 2 * c a := by
    have hc : max (nineAnchorConditionedCross 19 (p a) (q a)) (if p a = 2 then 3 else 0) ≤ c a := by
      apply max_le (hCross a ha)
      split
      · exact hThree hLimit1 a ha ‹p a = 2›
      · exact Nat.zero_le _
    exact (hAffine a ha).2.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hc) _)
  have hBound2 := sum_le_sum hSecond
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hSize] at hBound2
  refine ⟨by omega, fun hP => ?_⟩
  have hLimit2 : e ≤ 58 := by omega
  have hThird (a : V) (ha : a ∈ I) : 6 * p a + q a ≤ 8 + c a := by
    have hc : max (nineAnchorConditionedCross 19 (p a) (q a)) (if p a = 2 then 4 else 0) ≤ c a := by
      apply max_le (hCross a ha)
      split
      · exact hFour hLimit2 a ha ‹p a = 2›
      · exact Nat.zero_le _
    exact (hAffine a ha).2.2.trans (Nat.add_le_add_left hc _)
  have hBound3 := sum_le_sum hThird
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hSize] at hBound3
  omega

private def nineteenPenalty (p q : Nat) : Nat := if p = 1 ∧ q = 0 then 2 else 0

private theorem nineteen_final_affine : ∀ (p : Fin 6) (q : Fin 3), p.val + q.val ≤ 5 →
    let c := max (nineAnchorConditionedCross 19 p.val q.val) (if p.val = 2 then 6 else 0)
    (6 * p.val + q.val + nineteenPenalty p.val q.val ≤ 8 + c) ∧
    (nineteenPenalty p.val q.val = 0 →
      25 * p.val + 3 * q.val + 3 * (2 * q.val + nineAnchorRemainderCap (p.val + q.val)) ≤ 58 + 3 * c) := by
  decide +kernel

theorem nine_anchor_nineteen_effective_fifty_absurd {V : Type*} [DecidableEq V] {I : Finset V}
    (p q s c : V → Nat) {e ord : Nat} (hSize : I.card = 9)
    (hPack : 28 ≤ ∑ a ∈ I, p a) (hOrd : 38 ≤ ord + ∑ a ∈ I, q a)
    (hLinks : 38 ≤ (∑ a ∈ I, s a) + (∑ a ∈ I, q a))
    (hBudget : 2 * e + ord + (∑ a ∈ I, c a) ≤ 247) (hFloor : 56 ≤ e)
    (hOccupied : ∀ a ∈ I, p a + q a ≤ 5 ∧ q a ≤ 2 ∧ s a ≤ q a + nineAnchorRemainderCap (p a + q a))
    (hCross : ∀ a ∈ I, nineAnchorConditionedCross 19 (p a) (q a) ≤ c a)
    (hSix : ∀ a ∈ I, p a = 2 → 6 ≤ c a) : False := by
  have hAffine (a : V) (ha : a ∈ I) := nineteen_final_affine
    ⟨p a, by have h := (hOccupied a ha).1; omega⟩
    ⟨q a, by have h := (hOccupied a ha).2.1; omega⟩ (hOccupied a ha).1
  have hCost (a : V) (ha : a ∈ I) : max (nineAnchorConditionedCross 19 (p a) (q a))
      (if p a = 2 then 6 else 0) ≤ c a := by
    apply max_le (hCross a ha)
    split
    · exact hSix a ha ‹p a = 2›
    · exact Nat.zero_le _
  have hFirst (a : V) (ha : a ∈ I) : 6 * p a + q a + nineteenPenalty (p a) (q a) ≤ 8 + c a :=
    (hAffine a ha).1.trans (Nat.add_le_add_left (hCost a ha) _)
  have hBound := sum_le_sum hFirst
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hSize] at hBound
  have hPenalty : (∑ a ∈ I, nineteenPenalty (p a) (q a)) ≤ 1 := by omega
  have hLast (a : V) (ha : a ∈ I) : 25 * p a + 3 * q a + 3 * (s a + q a) ≤ 58 + 3 * c a := by
    have hPen := (single_le_sum (f := fun b => nineteenPenalty (p b) (q b))
      (fun _ _ => Nat.zero_le _) ha).trans hPenalty
    have hZero : nineteenPenalty (p a) (q a) = 0 := by
      by_cases h : p a = 1 ∧ q a = 0
      · simp [nineteenPenalty, h] at hPen
      · simp [nineteenPenalty, h]
    have hIneq := (hAffine a ha).2 hZero
    change 25 * p a + 3 * q a + 3 * (2 * q a + nineAnchorRemainderCap (p a + q a)) ≤
      58 + 3 * max (nineAnchorConditionedCross 19 (p a) (q a)) (if p a = 2 then 6 else 0) at hIneq
    have hs := (hOccupied a ha).2.2
    have hc := hCost a ha
    omega
  have hFinal := sum_le_sum hLast
  simp only [Nat.mul_add, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hSize] at hFinal
  omega

end Erdos151.Order67
