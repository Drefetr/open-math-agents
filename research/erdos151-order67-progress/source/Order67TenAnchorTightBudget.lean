import Order67TenAnchorBudget

/-! Equality in the twelve-vertex row with two size-two and eight size-three groups. -/
namespace Erdos151.Order67

open Finset

theorem ten_anchor_tight_cross_equalities {ι : Type*} (I : Finset ι) (size : ι → Nat)
    (unique cross : ι → Nat) {ordinary : Nat}
    (hSize : I.card = 10) (hTwo : (I.filter (fun a => size a = 2)).card = 2)
    (hOrdinary : 24 ≤ ordinary + ∑ a ∈ I, unique a)
    (hBudget : ordinary + ∑ a ∈ I, cross a ≤ 104)
    (hCross : ∀ a ∈ I, (if size a = 2 then 4 else 9) + unique a +
      (if size a = 2 ∧ 0 < unique a then 1 else 0) ≤ cross a) :
    ordinary + (∑ a ∈ I, unique a) = 24 ∧
      ∀ a ∈ I, cross a = (if size a = 2 then 4 else 9) + unique a ∧
        (size a = 2 → unique a = 0) := by
  let base := fun a => if size a = 2 then (4 : Nat) else 9
  have hThree : (I.filter (fun a => size a ≠ 2)).card = 8 := by
    have h := card_filter_add_card_filter_not (s := I) (fun a => size a = 2)
    rw [hTwo, hSize] at h
    change 2 + (I.filter (fun a => size a ≠ 2)).card = 10 at h
    omega
  have hBase : (∑ a ∈ I, base a) = 80 := by
    dsimp [base]
    rw [sum_ite, sum_const, sum_const, hTwo, hThree]
    decide +kernel
  have hLow (a : ι) (ha : a ∈ I) : base a + unique a ≤ cross a :=
    (Nat.le_add_right _ _).trans (hCross a ha)
  have hSum := sum_le_sum hLow
  rw [sum_add_distrib, hBase] at hSum
  have hOrdEq : ordinary + (∑ a ∈ I, unique a) = 24 := by omega
  have hCrossEq : (∑ a ∈ I, (base a + unique a)) = (∑ a ∈ I, cross a) := by
    rw [sum_add_distrib, hBase]
    omega
  have hPoint := (sum_eq_sum_iff_of_le hLow).mp hCrossEq
  refine ⟨hOrdEq, fun a ha => ⟨(hPoint a ha).symm, fun hs => ?_⟩⟩
  have h := hCross a ha
  rw [← hPoint a ha] at h
  by_contra! hUnique
  simp [base, hs, Nat.pos_of_ne_zero hUnique] at h

end Erdos151.Order67
