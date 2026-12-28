import TrioTables173
import TrioSelector173

namespace Erdos151.Cap21.Nested.Trio
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def tests28 : List Plan := [([47], []),([47], []),([47], []),([42], []),([42, 45], []),([26, 19, 42], [(10, [104]), (11, [105])]),([14, 4], [(8, []), (9, []), (10, []), (11, []), (12, []), (13, []), (14, [])]),([80, 4], [(8, []), (9, []), (10, []), (11, []), (12, []), (13, []), (14, [])]),([83, 36, 82], [(8, []), (9, []), (10, []), (11, []), (12, [])])]
theorem support28 : Certified choose → ∀ k, 20+k ≤ 28 → Row 28 k := by
  have ok : bandCheck choose 28 0 tests28 := by decide +kernel
  have sz : tests28.length = 9 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support28

private def tests29 : List Plan := [([47], []),([47], []),([47], []),([76], []),([76, 45], []),([21, 19, 76], []),([33, 4, 19], [(9, []), (10, []), (11, []), (12, []), (13, []), (14, [])]),([53, 4], [(8, []), (9, []), (10, []), (11, []), (12, []), (13, []), (14, [])]),([9, 4], [(8, []), (9, []), (10, []), (11, []), (12, [])]),([71, 36, 77], [(8, [])])]
theorem support29 : Certified choose → ∀ k, 20+k ≤ 29 → Row 29 k := by
  have ok : bandCheck choose 29 0 tests29 := by decide +kernel
  have sz : tests29.length = 10 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support29


end Erdos151.Cap21.Nested.Trio
