import TrioTables173
import TrioSelector173

namespace Erdos151.Cap21.Nested.Trio
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def tests38 : List Plan := [([0], []),([1], []),([1], []),([3], []),([3, 1], []),([8, 1], []),([5, 7, 8], []),([17, 7, 5, 8], []),([8, 7, 0], []),([17, 7, 8], []),([20, 7, 8, 40], []),([51, 7, 25], []),([25, 7, 20], []),([25, 7], []),([2, 7, 25], []),([2, 59], []),([2, 59], []),([2, 1], []),([2, 1], [])]
theorem support38 : Certified choose → ∀ k, 20+k ≤ 38 → Row 38 k := by
  have ok : bandCheck choose 38 0 tests38 := by decide +kernel
  have sz : tests38.length = 19 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support38

private def tests39 : List Plan := [([0], []),([1], []),([1], []),([3], []),([3, 1], []),([3, 1], []),([8, 1], []),([5, 7, 8], []),([17, 1, 8, 5], []),([8, 7], []),([68, 7, 8], []),([20, 7, 8, 1, 68], []),([20, 7, 8], []),([20, 59, 3, 25, 52], []),([0, 59, 3, 52, 13], []),([2, 59, 13], []),([2, 59], []),([2, 59], []),([2, 59], []),([2, 1], [])]
theorem support39 : Certified choose → ∀ k, 20+k ≤ 39 → Row 39 k := by
  have ok : bandCheck choose 39 0 tests39 := by decide +kernel
  have sz : tests39.length = 20 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support39


end Erdos151.Cap21.Nested.Trio
