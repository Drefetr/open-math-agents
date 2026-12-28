import TrioTables173
import TrioSelector173

namespace Erdos151.Cap21.Nested.Trio
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def tests26 : List Plan := [([47], []),([47], []),([47], []),([42, 4], []),([47, 45, 42, 21], []),([24, 45], [(9, [93]), (10, [94]), (11, [95]), (12, [96]), (13, [97]), (14, [98])]),([35, 4, 14], [(8, []), (9, []), (10, []), (11, []), (12, []), (13, []), (14, []), (15, []), (16, [])])]
theorem support26 : Certified choose → ∀ k, 20+k ≤ 26 → Row 26 k := by
  have ok : bandCheck choose 26 0 tests26 := by decide +kernel
  have sz : tests26.length = 7 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support26

private def tests27 : List Plan := [([47], []),([47], []),([47], []),([42, 4], []),([47, 45, 42], []),([43, 45], [(9, [99]), (10, [100]), (11, [101]), (12, [102]), (13, [103])]),([14, 4], [(8, []), (9, []), (10, []), (11, []), (12, []), (13, []), (14, []), (15, []), (16, [])]),([35, 36, 4], [(8, []), (9, []), (10, []), (11, []), (12, []), (13, []), (14, [])])]
theorem support27 : Certified choose → ∀ k, 20+k ≤ 27 → Row 27 k := by
  have ok : bandCheck choose 27 0 tests27 := by decide +kernel
  have sz : tests27.length = 8 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support27


end Erdos151.Cap21.Nested.Trio
