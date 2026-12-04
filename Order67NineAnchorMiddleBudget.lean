import Order67NineAnchorCrossCosts

/-! Affine contact budgets for residue orders twenty through twenty-two. -/
namespace Erdos151.Order67

open Finset

private def middleCross (z p q : Nat) : Nat :=
  max (nineAnchorConditionedCross z p q) (max (if p = 1 then q else 0) (if p = 2 then 6 else 0))

private theorem middle_cross_le {z p q c : Nat}
    (hCross : nineAnchorConditionedCross z p q ≤ c)
    (hOne : p = 1 → q ≤ c) (hTwo : p = 2 → 6 ≤ c) : middleCross z p q ≤ c := by
  refine max_le hCross (max_le ?_ ?_)
  · split
    · exact hOne ‹p = 1›
    · exact Nat.zero_le _
  · split
    · exact hTwo ‹p = 2›
    · exact Nat.zero_le _

private theorem middle_affine : ∀ (p : Fin 6) (q : Fin 3), p.val + q.val ≤ 5 →
    let p := p.val
    let q := q.val
    (7 * p + q ≤ 10 + nineAnchorConditionedCross 21 p q) ∧
    (7 * p + q ≤ 9 + nineAnchorConditionedCross 22 p q) ∧
    (20 * p + 3 * q ≤ 26 + 3 * max (nineAnchorConditionedCross 21 p q) (if p = 2 then 6 else 0)) ∧
    (17 * p + 3 * q ≤ 17 + 3 * middleCross 20 p q) ∧
    (6 * p + q ≤ 6 + middleCross 21 p q) ∧
    (13 * p + 2 * q ≤ 14 + 2 * middleCross 22 p q) := by
  decide +kernel

theorem nine_anchor_middle_baseline_budget {V : Type*} [DecidableEq V] {I : Finset V}
    (p q c : V → Nat) {z e ord : Nat} (hSize : I.card = 9)
    (hOrder : z = 21 ∨ z = 22)
    (hPack : 66 ≤ (∑ a ∈ I, p a) + 2 * z) (hOrd : 2 * z ≤ ord + ∑ a ∈ I, q a)
    (hBudget : 2 * e + ord + (∑ a ∈ I, c a) ≤ 13 * z)
    (hOccupied : ∀ a ∈ I, p a + q a ≤ 5 ∧ q a ≤ 2)
    (hCross : ∀ a ∈ I, nineAnchorConditionedCross z (p a) (q a) ≤ c a) :
    e ≤ if z = 21 then 76 else 84 := by
  have hPoint (a : V) (ha : a ∈ I) : 7 * p a + q a ≤ 31 - z + c a := by
    obtain ⟨hpq, hq⟩ := hOccupied a ha
    have hAffine := middle_affine ⟨p a, by omega⟩ ⟨q a, by omega⟩ hpq
    have h := hCross a ha
    rcases hOrder with rfl | rfl
    · exact hAffine.1.trans (Nat.add_le_add_left h _)
    · exact hAffine.2.1.trans (Nat.add_le_add_left h _)
  have hSum := sum_le_sum hPoint
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hSize] at hSum
  rcases hOrder with rfl | rfl <;> simp at hSum ⊢ <;> omega

theorem nine_anchor_twenty_one_size_two_budget {V : Type*} [DecidableEq V] {I : Finset V}
    (p q c : V → Nat) {e ord : Nat} (hSize : I.card = 9)
    (hPack : 24 ≤ ∑ a ∈ I, p a) (hOrd : 42 ≤ ord + ∑ a ∈ I, q a)
    (hBudget : 2 * e + ord + (∑ a ∈ I, c a) ≤ 273)
    (hOccupied : ∀ a ∈ I, p a + q a ≤ 5 ∧ q a ≤ 2)
    (hCross : ∀ a ∈ I, nineAnchorConditionedCross 21 (p a) (q a) ≤ c a)
    (hTwo : ∀ a ∈ I, p a = 2 → 6 ≤ c a) : e ≤ 74 := by
  have hPoint (a : V) (ha : a ∈ I) : 20 * p a + 3 * q a ≤ 26 + 3 * c a := by
    obtain ⟨hpq, hq⟩ := hOccupied a ha
    have hAffine := (middle_affine ⟨p a, by omega⟩ ⟨q a, by omega⟩ hpq).2.2.1
    refine hAffine.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (max_le (hCross a ha) ?_)) _)
    split
    · exact hTwo a ha ‹p a = 2›
    · exact Nat.zero_le _
  have hSum := sum_le_sum hPoint
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hSize] at hSum
  omega

theorem nine_anchor_middle_strengthened_budget {V : Type*} [DecidableEq V] {I : Finset V}
    (p q c : V → Nat) {z e ord : Nat} (hSize : I.card = 9)
    (hOrder : 20 ≤ z ∧ z ≤ 22)
    (hPack : 66 ≤ (∑ a ∈ I, p a) + 2 * z) (hOrd : 2 * z ≤ ord + ∑ a ∈ I, q a)
    (hBudget : 2 * e + ord + (∑ a ∈ I, c a) ≤ 13 * z)
    (hOccupied : ∀ a ∈ I, p a + q a ≤ 5 ∧ q a ≤ 2)
    (hCross : ∀ a ∈ I, nineAnchorConditionedCross z (p a) (q a) ≤ c a)
    (hOne : ∀ a ∈ I, p a = 1 → q a ≤ c a) (hTwo : ∀ a ∈ I, p a = 2 → 6 ≤ c a) :
    e ≤ if z = 20 then 61 else if z = 21 then 70 else 81 := by
  obtain ⟨hLow, hHigh⟩ := hOrder
  have hOrders : z = 20 ∨ z = 21 ∨ z = 22 := by omega
  let w := if z = 20 then 17 else if z = 21 then 6 else 13
  let d := if z = 20 then 3 else if z = 21 then 1 else 2
  let b := if z = 20 then 17 else if z = 21 then 6 else 14
  have hPoint (a : V) (ha : a ∈ I) : w * p a + d * q a ≤ b + d * c a := by
    obtain ⟨hpq, hq⟩ := hOccupied a ha
    have hAffine := (middle_affine ⟨p a, by omega⟩ ⟨q a, by omega⟩ hpq).2.2.2
    have h := middle_cross_le (hCross a ha) (hOne a ha) (hTwo a ha)
    refine Nat.le_trans ?_ (Nat.add_le_add_left (Nat.mul_le_mul_left d h) b)
    dsimp only [w, d, b]
    rcases hOrders with rfl | rfl | rfl
    · exact hAffine.1
    · simpa using hAffine.2.1
    · exact hAffine.2.2
  have hSum := sum_le_sum hPoint
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hSize] at hSum
  dsimp only [w, d, b] at hSum
  rcases hOrders with rfl | rfl | rfl <;> simp at hSum ⊢ <;> omega

end Erdos151.Order67
