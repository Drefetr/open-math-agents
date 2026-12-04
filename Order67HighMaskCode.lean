import Mathlib.Data.Nat.Bitwise
import Order67RootMaskOrbit

/-! Finite-set semantics for little-endian numeric row masks. -/
namespace Erdos151.Order67

open Finset

def maskFinset {n : Nat} (mask : Nat) : Finset (Fin n) :=
  univ.filter fun j => mask.testBit j.val

@[simp] theorem mem_maskFinset {n mask : Nat} {j : Fin n} :
    j ∈ maskFinset mask ↔ mask.testBit j.val = true := by
  simp [maskFinset]

@[simp] theorem maskFinset_rootMaskCode {n : Nat} (S : Finset (Fin n)) :
    maskFinset (rootMaskCode S) = S := by
  ext j
  simp

theorem rootMaskCode_bound {n : Nat} (S : Finset (Fin n)) : rootMaskCode S < 2 ^ n := by
  simpa [rootMaskCode] using
    (BitVec.ofBoolListLE (List.ofFn fun j : Fin n => decide (j ∈ S))).isLt

theorem rootMaskCode_testBit_of_le {n i : Nat} (S : Finset (Fin n)) (h : n ≤ i) :
    (rootMaskCode S).testBit i = false :=
  Nat.testBit_eq_false_of_lt ((rootMaskCode_bound S).trans_le (Nat.pow_le_pow_right (by decide) h))

@[simp] theorem rootMaskCode_empty {n : Nat} : rootMaskCode (∅ : Finset (Fin n)) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · simpa using rootMaskCode_testBit (∅ : Finset (Fin n)) ⟨i, hi⟩
  · simpa using rootMaskCode_testBit_of_le (∅ : Finset (Fin n)) (by omega : n ≤ i)

theorem rootMaskCode_insert {n : Nat} (j : Fin n) (S : Finset (Fin n)) :
    rootMaskCode S ||| 2 ^ j.val = rootMaskCode (insert j S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · let k : Fin n := ⟨i, hi⟩
    change (rootMaskCode S ||| 2 ^ j.val).testBit k.val =
      (rootMaskCode (insert j S)).testBit k.val
    rw [Nat.testBit_or, Nat.testBit_two_pow, rootMaskCode_testBit, rootMaskCode_testBit]
    by_cases h : j = k <;> by_cases hk : k ∈ S <;> simp [mem_insert, h, eq_comm, hk, Fin.val_inj]
  · have hOff : j.val ≠ i := by have := j.isLt; omega
    rw [Nat.testBit_or, Nat.testBit_two_pow, rootMaskCode_testBit_of_le S (by omega),
      rootMaskCode_testBit_of_le _ (by omega)]
    simp [hOff]

theorem rootMaskCode_and_eq_zero {n : Nat} {S : Finset (Fin n)} {m : Nat}
    (h : Disjoint S (maskFinset m)) : rootMaskCode S &&& m = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · let j : Fin n := ⟨i, hi⟩
    change (rootMaskCode S &&& m).testBit j.val = (0 : Nat).testBit j.val
    rw [Nat.testBit_and, rootMaskCode_testBit]
    by_cases hj : j ∈ S
    · have hm : m.testBit j.val = false := by
        simpa using (Finset.disjoint_left.mp h hj : j ∉ maskFinset m)
      simp [hj, hm]
    · simp [hj]
  · simp [Nat.testBit_and, rootMaskCode_testBit_of_le S (by omega : n ≤ i)]

end Erdos151.Order67
