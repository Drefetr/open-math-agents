import TrioTables173
import TrioSelector173

namespace Erdos151.Cap21.Nested.Trio
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def tests40 : List Plan := [([0], []),([1], []),([1], []),([3], []),([3, 1], []),([3, 1], []),([3, 1], []),([16, 1], []),([5, 1, 8, 16], []),([17, 1, 8, 3, 5, 16], []),([20, 1, 8], []),([20, 1, 8, 3, 16], []),([20, 1, 8, 3, 16], []),([20, 1, 3, 13], []),([0, 59, 13, 3], []),([0, 1, 13, 3], []),([2, 1, 3, 13], []),([2, 1, 59], []),([2, 1, 59], []),([2, 59], []),([2, 1], [])]
theorem support40 : Certified choose → ∀ k, 20+k ≤ 40 → Row 40 k := by
  have ok : bandCheck choose 40 0 tests40 := by decide +kernel
  have sz : tests40.length = 21 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support40

private def tests41 : List Plan := [([0], []),([1], []),([1], []),([1], []),([3, 1], []),([3, 1], []),([3, 1], []),([3, 1, 0], []),([16, 1, 3], []),([5, 1, 16, 3], []),([17, 1, 3, 16, 5], []),([13, 1, 3, 0], []),([0, 1, 3, 16], []),([0, 1, 3, 13], []),([13, 1, 3, 0], []),([0, 1, 3, 13], []),([0, 1, 3, 13], []),([2, 1, 3], []),([2, 1, 3], []),([2, 1, 3], []),([2, 1, 3], []),([2, 1], [])]
theorem support41 : Certified choose → ∀ k, 20+k ≤ 41 → Row 41 k := by
  have ok : bandCheck choose 41 0 tests41 := by decide +kernel
  have sz : tests41.length = 22 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support41


end Erdos151.Cap21.Nested.Trio
