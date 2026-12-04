import Order67NineAnchorCrossCosts
import Order67NineAnchorLinkCaps

/-! Joint budgets for a nine-anchor effective sum below fifty. -/
namespace Erdos151.Order67

open Finset

/-- Edge floors sufficient for the effective-49 exclusion. -/
def nineAnchorFiftyEdgeFloor : Nat → Nat
  | 15 => 8
  | 16 => 21
  | 17 => 31
  | 18 => 45
  | 19 => 57
  | 20 => 66
  | 21 => 74
  | 22 => 82
  | 23 => 90
  | 24 => 98
  | 25 => 110
  | 26 => 123
  | _ => 0

private def slope (z : Nat) : Nat :=
  if z ≤ 16 then 15 else if z ≤ 18 then 16 else 7

private def offset : Nat → Nat
  | 15 => 55
  | 16 => 54
  | 17 => 56
  | 18 => 55
  | z => max 7 (31 - z)

private def linkWeight (z : Nat) : Nat :=
  if z ≤ 18 then 3 else 0

private def penalty : Nat → Nat → Nat
  | 19, 0 => 10
  | 19, 1 => 3
  | 19, 3 => 2
  | 19, 5 => 5
  | _, _ => 0

private theorem anchor_affine_finite : ∀ (order : Fin 12) (p : Fin 6) (q : Fin 3),
    p.val + q.val ≤ 5 →
    let z := order.val + 15
    slope z * p.val + q.val +
        linkWeight z * (q.val + nineAnchorRemainderCap (p.val + q.val) + q.val) +
        penalty z p.val ≤
      offset z + nineAnchorConditionedCross z p.val q.val := by decide +kernel

private theorem anchor_affine_cost {z p q s c : Nat}
    (hLow : 15 ≤ z) (hHigh : z ≤ 26) (hOcc : p + q ≤ 5) (hQ : q ≤ 2)
    (hs : s ≤ q + nineAnchorRemainderCap (p + q)) (hc : nineAnchorConditionedCross z p q ≤ c) :
    slope z * p + q + linkWeight z * (s + q) + penalty z p ≤ offset z + c := by
  let r : Fin 12 := ⟨z - 15, by omega⟩
  have h := anchor_affine_finite r ⟨p, by omega⟩ ⟨q, by omega⟩ hOcc
  have hr : r.val + 15 = z := by dsimp [r]; omega
  change slope (r.val + 15) * p + q +
      linkWeight (r.val + 15) * (q + nineAnchorRemainderCap (p + q) + q) +
      penalty (r.val + 15) p ≤ offset (r.val + 15) + nineAnchorConditionedCross (r.val + 15) p q at h
  rw [hr] at h
  have hLinks := Nat.mul_le_mul_left (linkWeight z) (Nat.add_le_add_right hs q)
  omega

theorem nine_anchor_seventeen_private_score {V : Type*} [DecidableEq V] {I : Finset V}
    (p q s c : V → Nat) {e ord : Nat} (hSize : I.card = 9)
    (hOrd : 34 ≤ ord + ∑ a ∈ I, q a)
    (hLinks : 34 ≤ (∑ a ∈ I, s a) + (∑ a ∈ I, q a))
    (hBudget : 2 * e + ord + (∑ a ∈ I, c a) ≤ 221)
    (hOccupied : ∀ a ∈ I, p a + q a ≤ 5 ∧ q a ≤ 2 ∧ s a ≤ q a + nineAnchorRemainderCap (p a + q a))
    (hCross : ∀ a ∈ I, nineAnchorConditionedCross 17 (p a) (q a) ≤ c a) :
    2 * e + 16 * (∑ a ∈ I, p a) ≤ 589 := by
  have hPoint (a : V) (ha : a ∈ I) : 16 * p a + q a + 3 * (s a + q a) ≤ 56 + c a := by
    obtain ⟨hP, hQ, hS⟩ := hOccupied a ha
    have h := anchor_affine_cost (z := 17) (by decide) (by decide) hP hQ hS (hCross a ha)
    simpa [slope, offset, linkWeight, penalty] using h
  have hSums := sum_le_sum hPoint
  simp only [Nat.mul_add, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hSize] at hSums
  omega

theorem nine_anchor_fifty_numeric_absurd {V : Type*} [DecidableEq V] {I : Finset V}
    (p q s c : V → Nat) {z e ord : Nat}
    (hSize : I.card = 9) (hLow : 15 ≤ z) (hHigh : z ≤ 26)
    (hPack : 67 ≤ (∑ a ∈ I, p a) + 2 * z)
    (hOrd : 2 * z ≤ ord + (∑ a ∈ I, q a))
    (hLinks : 2 * z ≤ (∑ a ∈ I, s a) + (∑ a ∈ I, q a))
    (hBudget : 2 * e + ord + (∑ a ∈ I, c a) ≤ 13 * z)
    (hOccupied : ∀ a ∈ I, p a + q a ≤ 5 ∧ q a ≤ 2 ∧ s a ≤ q a + nineAnchorRemainderCap (p a + q a))
    (hCross : ∀ a ∈ I, nineAnchorConditionedCross z (p a) (q a) ≤ c a)
    (hDensity : nineAnchorFiftyEdgeFloor z ≤ e) : False := by
  let P := ∑ a ∈ I, p a
  let Q := ∑ a ∈ I, q a
  let A := ∑ a ∈ I, s a
  let C := ∑ a ∈ I, c a
  let F := ∑ a ∈ I, penalty z (p a)
  have hPoint (a : V) (ha : a ∈ I) :
      slope z * p a + q a + linkWeight z * (s a + q a) + penalty z (p a) ≤ offset z + c a := by
    obtain ⟨hP, hQ, hS⟩ := hOccupied a ha
    exact anchor_affine_cost hLow hHigh hP hQ hS (hCross a ha)
  have hSums := sum_le_sum hPoint
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hSize] at hSums
  change slope z * P + Q + linkWeight z * (A + Q) + F ≤ 9 * offset z + C at hSums
  change 67 ≤ P + 2 * z at hPack
  change 2 * z ≤ ord + Q at hOrd
  change 2 * z ≤ A + Q at hLinks
  change 2 * e + ord + C ≤ 13 * z at hBudget
  have hLinkCredit := Nat.mul_le_mul_left (linkWeight z) hLinks
  have hJoint : 2 * e + slope z * P + linkWeight z * (2 * z) + F ≤ 11 * z + 9 * offset z := by omega
  have hZ : z = 19 := by
    interval_cases z <;> norm_num [slope, offset, linkWeight, nineAnchorFiftyEdgeFloor] at hJoint hDensity ⊢ <;> omega
  subst z
  norm_num [slope, offset, linkWeight, nineAnchorFiftyEdgeFloor] at hJoint hDensity
  have hP : P = 29 := by omega
  have hF : F = 0 := by omega
  have hEven (a : V) (ha : a ∈ I) : p a = 2 * (p a / 2) := by
    have hPen := single_le_sum (f := fun b => penalty 19 (p b)) (fun _ _ => Nat.zero_le _) ha
    change penalty 19 (p a) ≤ F at hPen
    rw [hF] at hPen
    have hp : p a ≤ 5 := by have h := (hOccupied a ha).1; omega
    interval_cases hp' : p a <;> first | omega | simp [penalty] at hPen
  have hTotal : P = 2 * (∑ a ∈ I, p a / 2) := by
    rw [mul_sum]
    exact sum_congr rfl hEven
  omega

end Erdos151.Order67
