import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic

/-! Exact lower-triangle encoding for the thirteen-high catalogue. -/
namespace Erdos151.Order67.RankTenJoint

open SimpleGraph

def rowOffset : ℕ → ℕ
  | 0 => 0
  | n + 1 => rowOffset n + n

theorem rowOffset_monotone : Monotone rowOffset := by
  apply monotone_nat_of_le_succ
  intro n
  change rowOffset n ≤ rowOffset n + n
  omega

theorem rowOffset_twice (n : ℕ) : 2 * rowOffset n = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      cases n with
      | zero => rfl
      | succ m =>
          simp only [Nat.succ_sub_one] at ih
          rw [rowOffset, Nat.mul_add, ih]
          simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
          ring

theorem rowOffset_native (n : ℕ) : rowOffset n = n * (n - 1) / 2 := by
  have h := rowOffset_twice n
  omega

theorem triangle_index_injective {i j k l : ℕ} (hji : j < i) (hlk : l < k)
    (hEqual : rowOffset i + j = rowOffset k + l) : i = k ∧ j = l := by
  have hd (a b c d : ℕ) (hab : a < b) (hc : c < a) : rowOffset a + c < rowOffset b + d := by
    have hh : rowOffset (a + 1) ≤ rowOffset b := rowOffset_monotone hab
    change rowOffset a + a ≤ rowOffset b at hh
    omega
  have h := le_antisymm (show i ≤ k by
    by_contra! h
    exact (Nat.ne_of_lt (hd k i l j h hlk)) hEqual.symm) (show k ≤ i by
    by_contra! h
    exact (Nat.ne_of_lt (hd i k j l h hji)) hEqual)
  subst k
  exact ⟨rfl,by omega⟩

theorem triangle_index_lt {n i j : ℕ} (hi : i < n) (hj : j < i) : rowOffset i + j < rowOffset n := by
  have h : rowOffset (i + 1) ≤ rowOffset n := rowOffset_monotone hi
  change rowOffset i + i ≤ rowOffset n at h
  omega

def graphOfTriangleCode (n code : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ code.testBit (rowOffset (max i.val j.val) + min i.val j.val) = true
  symm := ⟨fun i j h => ⟨h.1.symm, by simpa only [max_comm j.val i.val,min_comm j.val i.val] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n code : ℕ) : DecidableRel (graphOfTriangleCode n code).Adj := fun _ _ =>
  inferInstanceAs (Decidable (_ ∧ _))

theorem triangle_code_adj_of_lt {n code : ℕ} {i j : Fin n} (h : j < i) :
    (graphOfTriangleCode n code).Adj i j ↔ code.testBit (i.val * (i.val - 1) / 2 + j.val) = true := by
  change i ≠ j ∧ code.testBit (rowOffset (max i.val j.val) + min i.val j.val) = true ↔ _
  have hv : j.val ≤ i.val := h.le
  simp [h.ne.symm,max_eq_left hv,min_eq_right hv,rowOffset_native]

example : rowOffset 13 = 78 := by decide

#print axioms rowOffset_native
#print axioms triangle_index_injective
#print axioms triangle_code_adj_of_lt
end Erdos151.Order67.RankTenJoint
