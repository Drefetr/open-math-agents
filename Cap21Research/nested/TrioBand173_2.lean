import TrioTables173
import TrioSelector173

namespace Erdos151.Cap21.Nested.Trio
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def tests24 : List Plan := [([47], []),([47], []),([47], []),([74], []),([46, 45, 74, 32, 63], [])]
theorem support24 : Certified choose → ∀ k, 20+k ≤ 24 → Row 24 k := by
  have ok : bandCheck choose 24 0 tests24 := by decide +kernel
  have sz : tests24.length = 5 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support24

private def tests25 : List Plan := [([47], []),([47], []),([47], []),([42, 4], []),([32, 45, 42, 79], []),([24, 4, 66], [(9, [86]), (10, [87]), (11, [88]), (12, [89]), (13, [90]), (14, [91]), (15, [92])])]
theorem support25 : Certified choose → ∀ k, 20+k ≤ 25 → Row 25 k := by
  have ok : bandCheck choose 25 0 tests25 := by decide +kernel
  have sz : tests25.length = 6 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support25


end Erdos151.Cap21.Nested.Trio
