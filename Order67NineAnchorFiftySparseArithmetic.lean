import Order67NineAnchorFiftyArithmetic
import Order67NineAnchorSparseSizeTwo

/-! Strengthen the effective-49 budget using the sparse size-two cross cost. -/
namespace Erdos151.Order67

open Finset

def nineAnchorFiftySparseEdgeFloor (z : Nat) : Nat :=
  match z with
  | 19 => 56
  | 20 => 63
  | 21 => 72
  | _ => nineAnchorFiftyEdgeFloor z

private def sparseCrossFloor (z p q : Nat) : Nat :=
  max (nineAnchorConditionedCross z p q) (if p = 2 then z - 16 else 0)

private def sparseScale (z : Nat) : Nat := if z = 21 then 3 else 2

private def sparseSlope (z : Nat) : Nat := if z = 21 then 20 else 13

private theorem middle_affine_finite : ∀ (order : Fin 3) (p : Fin 6) (q : Fin 3),
    p.val + q.val ≤ 5 → let z := 19 + order.val
    (7 * p.val + q.val ≤ 31 - z + nineAnchorConditionedCross z p.val q.val) ∧
      (sparseSlope z * p.val + sparseScale z * q.val + 4 ≤
        sparseScale z * (31 - z + sparseCrossFloor z p.val q.val)) := by decide +kernel

private theorem middle_affine {z p q : Nat} (hLow : 19 ≤ z) (hHigh : z ≤ 21)
    (hOcc : p + q ≤ 5) (hQ : q ≤ 2) :
    (7 * p + q ≤ 31 - z + nineAnchorConditionedCross z p q) ∧
      (sparseSlope z * p + sparseScale z * q + 4 ≤ sparseScale z * (31 - z + sparseCrossFloor z p q)) := by
  let r : Fin 3 := ⟨z - 19, by omega⟩
  have hz : 19 + r.val = z := by dsimp [r]; omega
  simpa only [hz] using middle_affine_finite r ⟨p, by omega⟩ ⟨q, by omega⟩ hOcc

private theorem middle_budget_absurd {V : Type*} [DecidableEq V] {I : Finset V}
    (p q c : V → Nat) {z e ord : Nat} (hSize : I.card = 9) (hLow : 19 ≤ z) (hHigh : z ≤ 21)
    (hPack : 67 ≤ (∑ a ∈ I, p a) + 2 * z)
    (hOrd : 2 * z ≤ ord + (∑ a ∈ I, q a))
    (hBudget : 2 * e + ord + (∑ a ∈ I, c a) ≤ 13 * z)
    (hOccupied : ∀ a ∈ I, p a + q a ≤ 5 ∧ q a ≤ 2)
    (hCross : ∀ a ∈ I, nineAnchorConditionedCross z (p a) (q a) ≤ c a)
    (hBoost : e ≤ nineAnchorSparseEdgeLimit z → ∀ a ∈ I, p a = 2 → z - 16 ≤ c a)
    (hDensity : nineAnchorFiftySparseEdgeFloor z ≤ e) : False := by
  let P := ∑ a ∈ I, p a
  let Q := ∑ a ∈ I, q a
  let C := ∑ a ∈ I, c a
  have hOld (a : V) (ha : a ∈ I) : 7 * p a + q a ≤ 31 - z + c a :=
    (middle_affine hLow hHigh (hOccupied a ha).1 (hOccupied a ha).2).1.trans
      (Nat.add_le_add_left (hCross a ha) _)
  have hPrevious := sum_le_sum hOld
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hSize] at hPrevious
  change 7 * P + Q ≤ 9 * (31 - z) + C at hPrevious
  change 67 ≤ P + 2 * z at hPack
  change 2 * z ≤ ord + Q at hOrd
  change 2 * e + ord + C ≤ 13 * z at hBudget
  have hLimit : e ≤ nineAnchorSparseEdgeLimit z := by
    interval_cases z <;> norm_num [nineAnchorSparseEdgeLimit] at hPrevious hPack hOrd hBudget ⊢ <;> omega
  have hNew (a : V) (ha : a ∈ I) :
      sparseSlope z * p a + sparseScale z * q a + 4 ≤ sparseScale z * (31 - z + c a) := by
    have hc : sparseCrossFloor z (p a) (q a) ≤ c a := by
      unfold sparseCrossFloor
      apply max_le (hCross a ha)
      split
      · exact hBoost hLimit a ha ‹p a = 2›
      · exact Nat.zero_le _
    exact (middle_affine hLow hHigh (hOccupied a ha).1 (hOccupied a ha).2).2.trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left hc _))
  have hStrong := sum_le_sum hNew
  simp only [Nat.mul_add, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hSize] at hStrong
  change sparseSlope z * P + sparseScale z * Q + 36 ≤
    sparseScale z * (9 * (31 - z)) + sparseScale z * C at hStrong
  interval_cases z <;> norm_num [sparseSlope, sparseScale, nineAnchorFiftySparseEdgeFloor] at hStrong hDensity hPack hOrd hBudget <;> omega

theorem nine_anchor_fifty_numeric_absurd_with_sparse_cross {V : Type*} [DecidableEq V] {I : Finset V}
    (p q s c : V → Nat) {z e ord : Nat}
    (hSize : I.card = 9) (hLow : 15 ≤ z) (hHigh : z ≤ 26)
    (hPack : 67 ≤ (∑ a ∈ I, p a) + 2 * z)
    (hOrd : 2 * z ≤ ord + (∑ a ∈ I, q a))
    (hLinks : 2 * z ≤ (∑ a ∈ I, s a) + (∑ a ∈ I, q a))
    (hBudget : 2 * e + ord + (∑ a ∈ I, c a) ≤ 13 * z)
    (hOccupied : ∀ a ∈ I, p a + q a ≤ 5 ∧ q a ≤ 2 ∧ s a ≤ q a + nineAnchorRemainderCap (p a + q a))
    (hCross : ∀ a ∈ I, nineAnchorConditionedCross z (p a) (q a) ≤ c a)
    (hBoost : 19 ≤ z → z ≤ 21 → e ≤ nineAnchorSparseEdgeLimit z → ∀ a ∈ I, p a = 2 → z - 16 ≤ c a)
    (hDensity : nineAnchorFiftySparseEdgeFloor z ≤ e) : False := by
  by_cases hMid : 19 ≤ z ∧ z ≤ 21
  · exact middle_budget_absurd p q c hSize hMid.1 hMid.2 hPack hOrd hBudget
      (fun a ha => ⟨(hOccupied a ha).1, (hOccupied a ha).2.1⟩) hCross (hBoost hMid.1 hMid.2) hDensity
  have hEdgeFloor : nineAnchorFiftyEdgeFloor z ≤ e := by
    interval_cases z <;> simp_all [nineAnchorFiftySparseEdgeFloor]
  exact nine_anchor_fifty_numeric_absurd p q s c hSize hLow hHigh hPack hOrd hLinks hBudget hOccupied hCross hEdgeFloor

end Erdos151.Order67
