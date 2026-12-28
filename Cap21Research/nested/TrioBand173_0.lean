import TrioTables173
import TrioSelector173

namespace Erdos151.Cap21.Nested.Trio
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def tests20 : List Plan := [([47], [])]
theorem support20 : Certified choose → ∀ k, 20+k ≤ 20 → Row 20 k := by
  have ok : bandCheck choose 20 0 tests20 := by decide +kernel
  have sz : tests20.length = 1 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support20

private def tests21 : List Plan := [([47], []),([47], [])]
theorem support21 : Certified choose → ∀ k, 20+k ≤ 21 → Row 21 k := by
  have ok : bandCheck choose 21 0 tests21 := by decide +kernel
  have sz : tests21.length = 2 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support21


end Erdos151.Cap21.Nested.Trio
