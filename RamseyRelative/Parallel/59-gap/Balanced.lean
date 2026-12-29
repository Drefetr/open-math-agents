import Prepare
import Merge

/-! Two extremal blocks and arbitrary further steps of the checked
four-point comparison. All orders are the internally constructed maxima. -/
namespace Erdos151.RamseyRelative.Gap
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Triple
open Erdos151.RamseyRelative.Direct (Enumeration weight weight_nil weight_cons)
open Erdos151.RamseyRelative.Four

variable {p q : Nat}

theorem balanced_square (hp : 1 ≤ p) (pq : p ≤ q) (hq : 3 ≤ q) :
    WithSquare (p+q) (M p + M q + p + 1) := by
  obtain ⟨A⟩ := first_block hp (Nat.le_refl (p-1))
  obtain ⟨B, ⟨W⟩⟩ := second_block hq (k := p-1) (by omega)
  have h := merge_blocks A B W
  rwa [show M p + M q + (p-1) + 2 = M p + M q + p + 1 by omega] at h

theorem two_block (hp : 1 ≤ p) (pq : p ≤ q) (hq : 3 ≤ q) :
    M p + M q + p + 1 ≤ M (p+q) :=
  realized_iff.mp (forget_square (balanced_square hp pq hq))

/-- The requested iterated two-block comparison. -/
theorem two_block_iterated (hp : 1 ≤ p) (pq : p ≤ q) (hq : 3 ≤ q) (j : Nat) :
    M p + M q + p + 1 + 4*j ≤ M (p+q+j) :=
  Nat.le_trans (Nat.add_le_add_right (two_block hp pq hq) (4*j))
    (iterated_gap (q := p+q) (by omega) j)

theorem two_block_witness (hp : 1 ≤ p) (pq : p ≤ q) (hq : 3 ≤ q) (j : Nat) :
    WithSquare (p+q+j) (M p + M q + p + 1 + 4*j) :=
  iterate_square (balanced_square hp pq hq) j

/-- Ramsey threshold indexing, using R3 (r+1) = M r + 1. -/
theorem two_block_threshold (hp : 1 ≤ p) (pq : p ≤ q) (hq : 3 ≤ q) (j : Nat) :
    R3 (p+1) + R3 (q+1) + p + 4*j ≤ R3 (p+q+j+1) := by
  change M p + 1 + (M q + 1) + p + 4*j ≤ M (p+q+j) + 1
  have h := two_block_iterated hp pq hq j
  omega

end Erdos151.RamseyRelative.Gap
