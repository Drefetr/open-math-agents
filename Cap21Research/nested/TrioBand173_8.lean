import TrioTables173
import TrioSelector173

namespace Erdos151.Cap21.Nested.Trio
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def tests36 : List Plan := [([0], []),([47], []),([3], []),([3, 4], []),([8, 4, 5], []),([17, 4, 5, 8], []),([5, 4, 8], []),([40, 7, 8], []),([10, 7, 8, 40], []),([10, 7, 27, 57], []),([6, 7, 15], []),([6, 7, 15], []),([15, 7], []),([2, 7], []),([2, 7], []),([2, 7], []),([2, 7], [])]
theorem support36 : Certified choose → ∀ k, 20+k ≤ 36 → Row 36 k := by
  have ok : bandCheck choose 36 0 tests36 := by decide +kernel
  have sz : tests36.length = 17 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support36

private def tests37 : List Plan := [([0], []),([1], []),([3], []),([3, 1], []),([8, 1], []),([8, 1, 5], []),([17, 7, 5, 8], []),([8, 1, 5], []),([10, 7, 27], []),([10, 7, 27], []),([10, 7, 27, 40], []),([39, 7, 8, 61], []),([39, 7, 25], []),([2, 7, 25], []),([2, 7], []),([2, 7], []),([2, 7], []),([2, 1], [])]
theorem support37 : Certified choose → ∀ k, 20+k ≤ 37 → Row 37 k := by
  have ok : bandCheck choose 37 0 tests37 := by decide +kernel
  have sz : tests37.length = 18 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support37


end Erdos151.Cap21.Nested.Trio
