import TrioTables173
import TrioSelector173

namespace Erdos151.Cap21.Nested.Trio
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def tests22 : List Plan := [([47], []),([47], []),([47], [])]
theorem support22 : Certified choose → ∀ k, 20+k ≤ 22 → Row 22 k := by
  have ok : bandCheck choose 22 0 tests22 := by decide +kernel
  have sz : tests22.length = 3 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support22

private def tests23 : List Plan := [([47], []),([47], []),([47], []),([63, 4], [])]
theorem support23 : Certified choose → ∀ k, 20+k ≤ 23 → Row 23 k := by
  have ok : bandCheck choose 23 0 tests23 := by decide +kernel
  have sz : tests23.length = 4 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support23


end Erdos151.Cap21.Nested.Trio
