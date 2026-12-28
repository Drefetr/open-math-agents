import TrioTables173
import TrioSelector173

namespace Erdos151.Cap21.Nested.Trio
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def tests34 : List Plan := [([47], []),([47], []),([47], []),([8, 4, 47], []),([8, 4, 5], []),([62, 19, 5], []),([62, 4, 23], []),([50, 4, 23, 38, 1, 58], []),([28, 7, 38], [(9, [261, 262, 263, 264, 265, 266]), (10, [267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278])]),([60, 7, 37], [(9, [279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296])]),([54, 7, 37], []),([54, 7, 29, 55], []),([11, 7, 29], []),([2, 7], []),([2, 7], [])]
theorem support34 : Certified choose → ∀ k, 20+k ≤ 34 → Row 34 k := by
  have ok : bandCheck choose 34 0 tests34 := by decide +kernel
  have sz : tests34.length = 15 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support34

private def tests35 : List Plan := [([47], []),([47], []),([3], []),([8, 4], []),([17, 19, 5], []),([8, 4, 5], []),([62, 4, 23], []),([62, 7, 23, 8], []),([62, 7, 38, 23], []),([31, 7, 27], [(9, [297, 298, 299, 300, 301, 302])]),([6, 7, 15, 55], []),([6, 7, 15], []),([11, 7, 15], []),([2, 7], []),([2, 7], []),([2, 59], [])]
theorem support35 : Certified choose → ∀ k, 20+k ≤ 35 → Row 35 k := by
  have ok : bandCheck choose 35 0 tests35 := by decide +kernel
  have sz : tests35.length = 16 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support35


end Erdos151.Cap21.Nested.Trio
