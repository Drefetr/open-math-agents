import Order67NineAnchorFiftyArithmetic

/-! Effective sum 51 at residue order seventeen forces a large ordinary link. -/
namespace Erdos151.Order67

open Finset

private def seventeenPrivatePenalty (p : Nat) : Nat := if p = 0 ∨ p = 5 then 9 else 0

private theorem seventeen_large_link_affine : ∀ (p : Fin 6) (q : Fin 3),
    p.val + q.val ≤ 5 →
    13 * p.val + 2 * q.val + (2 * q.val + nineAnchorRemainderCap (p.val + q.val)) +
      seventeenPrivatePenalty p.val ≤
      26 + 2 * max (nineAnchorConditionedCross 17 p.val q.val) (if p.val = 2 then 4 else 0) := by
  decide +kernel

private theorem seventeen_small_link_point : ∀ (p : Fin 6) (q : Fin 3),
    p.val + q.val ≤ 5 → 1 ≤ p.val → p.val ≤ 4 →
    3 * p.val + min (q.val + nineAnchorRemainderCap (p.val + q.val)) 11 + q.val ≤ 14 := by
  decide +kernel

theorem nine_anchor_seventeen_large_link_of_budget {V : Type*} [DecidableEq V] {I : Finset V}
    (p q s c : V → Nat) {e ord : Nat} (hSize : I.card = 9)
    (hFloor : 41 ≤ e) (hPack : 31 ≤ ∑ a ∈ I, p a)
    (hOrd : 34 ≤ ord + ∑ a ∈ I, q a)
    (hLinks : 34 ≤ (∑ a ∈ I, s a) + ∑ a ∈ I, q a)
    (hBudget : 2 * e + ord + ∑ a ∈ I, c a ≤ 221)
    (hOccupied : ∀ a ∈ I, p a + q a ≤ 5 ∧ q a ≤ 2 ∧ s a ≤ q a + nineAnchorRemainderCap (p a + q a))
    (hCross : ∀ a ∈ I, nineAnchorConditionedCross 17 (p a) (q a) ≤ c a)
    (hTwo : ∀ a ∈ I, p a = 2 → 4 ≤ c a) :
    ∃ a ∈ I, 12 ≤ s a := by
  have hPoint (a : V) (ha : a ∈ I) : 13 * p a + 2 * q a + (s a + q a) +
      seventeenPrivatePenalty (p a) ≤ 26 + 2 * c a := by
    obtain ⟨hOcc, hQ, hS⟩ := hOccupied a ha
    have h := seventeen_large_link_affine ⟨p a, by omega⟩ ⟨q a, by omega⟩ hOcc
    have hLower : max (nineAnchorConditionedCross 17 (p a) (q a)) (if p a = 2 then 4 else 0) ≤ c a := by
      apply max_le (hCross a ha)
      split
      · exact hTwo a ha ‹p a = 2›
      · exact Nat.zero_le _
    change 13 * p a + 2 * q a + (2 * q a + nineAnchorRemainderCap (p a + q a)) +
      seventeenPrivatePenalty (p a) ≤
      26 + 2 * max (nineAnchorConditionedCross 17 (p a) (q a)) (if p a = 2 then 4 else 0) at h
    omega
  have hSum := sum_le_sum hPoint
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hSize] at hSum
  have hPenalty : (∑ a ∈ I, seventeenPrivatePenalty (p a)) ≤ 7 := by omega
  have hPrivate (a : V) (ha : a ∈ I) : 1 ≤ p a ∧ p a ≤ 4 := by
    have h := single_le_sum (f := fun x => seventeenPrivatePenalty (p x)) (fun _ _ => Nat.zero_le _) ha
    have hLow : p a ≠ 0 := fun hp => by
      have hAt : seventeenPrivatePenalty (p a) = 9 := by simp [seventeenPrivatePenalty, hp]
      rw [hAt] at h
      omega
    have hHigh : p a ≠ 5 := fun hp => by
      have hAt : seventeenPrivatePenalty (p a) = 9 := by simp [seventeenPrivatePenalty, hp]
      rw [hAt] at h
      omega
    have hOcc := (hOccupied a ha).1
    omega
  by_contra! hSmall
  have hSumSmall := sum_le_sum (s := I) (f := fun a => 3 * p a + s a + q a) (g := fun _ => 14) (by
    intro a ha
    obtain ⟨hOcc, hQ, hS⟩ := hOccupied a ha
    obtain ⟨hLo, hHi⟩ := hPrivate a ha
    have hSmallPoint := seventeen_small_link_point ⟨p a, by omega⟩ ⟨q a, by omega⟩ hOcc hLo hHi
    have hAt := le_min hS (show s a ≤ 11 by have := hSmall a ha; omega)
    change 3 * p a + min (q a + nineAnchorRemainderCap (p a + q a)) 11 + q a ≤ 14 at hSmallPoint
    omega)
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hSize] at hSumSmall
  omega

end Erdos151.Order67
