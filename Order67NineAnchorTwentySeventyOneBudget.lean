import Order67NineAnchorCrossCosts

/-! The numerical equality cases at effective sum 51 and residue order 20. -/
namespace Erdos151.Order67

open Finset

private theorem twenty_seventy_one_affine : ∀ (p : Fin 6) (q : Fin 3), p.val + q.val ≤ 5 →
    let p := p.val
    let q := q.val
    let cost := nineAnchorConditionedCross 20 p q
    (7 * p + q + 2 * (p % 2) ≤ 11 + cost) ∧
    (11 + cost ≤ 7 * p + q + 2 * (p % 2) →
      (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 0) ∨ (p = 3 ∧ q = 0) ∨ (p = 4 ∧ q ≤ 1)) := by
  decide +kernel

theorem nine_anchor_twenty_fifty_one_sparse_profile {V : Type*} [DecidableEq V] {I : Finset V}
    (p q c : V → Nat) {e ord : Nat} (hSize : I.card = 9)
    (hPack : 25 ≤ ∑ a ∈ I, p a) (hOrd : 40 ≤ ord + ∑ a ∈ I, q a)
    (hBudget : 2 * e + ord + (∑ a ∈ I, c a) ≤ 260)
    (hOccupied : ∀ a ∈ I, p a + q a ≤ 5 ∧ q a ≤ 2)
    (hCross : ∀ a ∈ I, nineAnchorConditionedCross 20 (p a) (q a) ≤ c a) :
    e ≤ 71 ∧ (e = 71 →
      (∃ a ∈ I, p a = 2 ∧ c a = 3) ∧
      ((∑ a ∈ I, q a) = 0 →
        (∀ a ∈ I, (p a = 2 ∧ c a = 3) ∨ (p a = 3 ∧ c a = 12) ∨ (p a = 4 ∧ c a = 17)) ∧
        (I.filter fun a => p a = 4).card = 3)) := by
  let w (a : V) := 7 * p a + q a + 2 * (p a % 2)
  let s (a : V) := 11 + c a - w a
  have hCheck (a : V) (ha : a ∈ I) :=
    twenty_seventy_one_affine ⟨p a, by have h := (hOccupied a ha).1; omega⟩
      ⟨q a, by have h := (hOccupied a ha).2; omega⟩ (hOccupied a ha).1
  have hPoint (a : V) (ha : a ∈ I) : w a ≤ 11 + c a :=
    (hCheck a ha).1.trans (Nat.add_le_add_left (hCross a ha) _)
  have hS (a : V) (ha : a ∈ I) : w a + s a = 11 + c a :=
    Nat.add_sub_of_le (hPoint a ha)
  have hSum := sum_congr (rfl : I = I) hS
  simp only [w, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hSize] at hSum
  have hParity := sum_congr (rfl : I = I) (fun a _ => (Nat.mod_add_div (p a) 2).symm)
  simp only [sum_add_distrib, ← mul_sum] at hParity
  change (∑ a ∈ I, p a) = (∑ a ∈ I, p a % 2) + 2 * (∑ a ∈ I, p a / 2) at hParity
  refine ⟨by omega, ?_⟩
  intro he
  have hExact : (∑ a ∈ I, p a) = 25 := by omega
  have hOdd : (∑ a ∈ I, p a % 2) = 1 := by omega
  have hSlack : (∑ a ∈ I, s a) = 0 := by omega
  have hTight (a : V) (ha : a ∈ I) : 11 + c a = 7 * p a + q a + 2 * (p a % 2) := by
    have h := (single_le_sum (f := s) (fun _ _ => Nat.zero_le _) ha)
    have hEq := hS a ha
    change 7 * p a + q a + 2 * (p a % 2) + s a = 11 + c a at hEq
    omega
  have hCase (a : V) (ha : a ∈ I) :
      (p a = 1 ∧ q a = 2) ∨ (p a = 2 ∧ q a = 0) ∨ (p a = 3 ∧ q a = 0) ∨ (p a = 4 ∧ q a ≤ 1) := by
    apply (hCheck a ha).2
    have h := hCross a ha
    have ht := hTight a ha
    change 11 + nineAnchorConditionedCross 20 (p a) (q a) ≤ 7 * p a + q a + 2 * (p a % 2)
    omega
  have hTwo : ∃ a ∈ I, p a = 2 := by
    by_contra! hNone
    have hLocal (a : V) (ha : a ∈ I) : 4 ≤ p a + 3 * (p a % 2) := by
      rcases hCase a ha with h | h | h | h
      · simp [h.1]
      · exact (hNone a ha h.1).elim
      · simp [h.1]
      · simp [h.1]
    have h := sum_le_sum hLocal
    simp only [sum_const, smul_eq_mul, hSize, sum_add_distrib, ← mul_sum, hExact, hOdd] at h
    omega
  obtain ⟨a, ha, hp⟩ := hTwo
  have hCostTwo : c a = 3 := by
    have hT := hTight a ha
    rcases hCase a ha with h | h | h | h <;> omega
  refine ⟨⟨a, ha, hp, hCostTwo⟩, ?_⟩
  intro hQ
  have hProfile (b : V) (hb : b ∈ I) :
      (p b = 2 ∧ c b = 3) ∨ (p b = 3 ∧ c b = 12) ∨ (p b = 4 ∧ c b = 17) := by
    have hQb := single_le_sum (f := q) (fun _ _ => Nat.zero_le _) hb
    have ht := hTight b hb
    rcases hCase b hb with h | h | h | h <;> omega
  refine ⟨hProfile, ?_⟩
  have hCount (b : V) (hb : b ∈ I) : p b = 2 + p b % 2 + 2 * (if p b = 4 then 1 else 0) := by
    rcases hProfile b hb with h | h | h <;> simp [h.1]
  have h := sum_congr (rfl : I = I) hCount
  simp only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, hSize, hExact, hOdd] at h
  rw [← sum_filter] at h
  simp only [sum_const, smul_eq_mul, Nat.mul_one] at h
  omega

end Erdos151.Order67
