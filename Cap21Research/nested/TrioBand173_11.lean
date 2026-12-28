import TrioTables173
import TrioSelector173

namespace Erdos151.Cap21.Nested.Trio
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def tests42 : List Plan := [([0], []),([1], []),([3], []),([3], []),([3], []),([3, 1], []),([3, 1], []),([3, 1], []),([16, 1, 3], []),([16, 1, 3], []),([5, 1, 3, 16], []),([85, 1, 3, 16, 84], []),([0, 1, 3], []),([0, 1, 3], []),([0, 1, 3], []),([0, 1, 3], []),([0, 1, 3], []),([11, 1, 3], []),([2, 1, 3], []),([2, 1, 3], []),([2, 1, 3], []),([2, 1, 3], []),([3, 1], [])]
theorem support42 : Certified choose → ∀ k, 20+k ≤ 42 → Row 42 k := by
  have ok : bandCheck choose 42 0 tests42 := by decide +kernel
  have sz : tests42.length = 23 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support42

private def tests43 : List Plan := [([0], []),([3], []),([3], []),([3], []),([3], []),([3, 1], []),([3, 1], []),([3, 1], []),([3, 1], []),([16, 1, 3], []),([16, 1, 3], []),([17, 1, 3, 16, 84], []),([17, 1, 3, 16, 5], []),([0, 1, 3], []),([0, 1, 3], []),([0, 1, 3], []),([0, 1, 3], []),([3, 1, 0], []),([11, 1, 3], []),([2, 1, 3], []),([2, 1, 3], []),([3, 1], []),([3, 1], []),([3, 1, 56], [])]
theorem support43 : Certified choose → ∀ k, 20+k ≤ 43 → Row 43 k := by
  have ok : bandCheck choose 43 0 tests43 := by decide +kernel
  have sz : tests43.length = 24 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support43


end Erdos151.Cap21.Nested.Trio
