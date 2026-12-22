import Mathlib.Data.Nat.Basic
import Lean.Elab.Tactic.Omega

/-! One-based variable offsets in the PySAT sequential-counter traversal. -/

namespace Erdos151.Order67

/-- The first two columns allocate interleaved pairs; later columns allocate
their `k` positions consecutively. Coordinates are zero based, offsets one
based. -/
def sequentialOffset (k a j : Nat) : Nat :=
  if a < 2 then 2 * j + a + 1 else a * k + j + 1

theorem sequentialOffset_pos (k a j : Nat) : 0 < sequentialOffset k a j := by
  unfold sequentialOffset
  split <;> omega

/-- A coordinate in a `p` by `k` counter lies within its allocated block. -/
theorem sequentialOffset_le_block {p k a j : Nat}
    (hp : 2 ≤ p) (ha : a < p) (hj : j < k) : sequentialOffset k a j ≤ p * k := by
  unfold sequentialOffset
  split
  · have hpk : 2 * k ≤ p * k := Nat.mul_le_mul_right k hp
    omega
  · have hpk : (a + 1) * k ≤ p * k := Nat.mul_le_mul_right k (by omega)
    rw [Nat.add_mul] at hpk
    omega

/-- Different counter coordinates cannot share an offset when both row
coordinates are below `k`. The number of columns need not be bounded. -/
theorem sequentialOffset_injective {k a b i j : Nat}
    (hi : i < k) (hj : j < k)
    (hEq : sequentialOffset k a i = sequentialOffset k b j) : a = b ∧ i = j := by
  unfold sequentialOffset at hEq
  split at hEq <;> rename_i ha <;> split at hEq <;> rename_i hb
  · omega
  · have hbk : 2 * k ≤ b * k := Nat.mul_le_mul_right k (by omega)
    omega
  · have hak : 2 * k ≤ a * k := Nat.mul_le_mul_right k (by omega)
    omega
  · have hCol : a = b := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hab | hba
      · have hm : (a + 1) * k ≤ b * k := Nat.mul_le_mul_right k hab
        rw [Nat.add_mul] at hm
        omega
      · have hm : (b + 1) * k ≤ a * k := Nat.mul_le_mul_right k hba
        rw [Nat.add_mul] at hm
        omega
    subst b
    exact ⟨rfl, by omega⟩

end Erdos151.Order67
