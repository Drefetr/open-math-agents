import TrioTables173
import TrioSelector173

namespace Erdos151.Cap21.Nested.Trio
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def tests30 : List Plan := [([47], []),([47], []),([47], []),([47], []),([21, 4], []),([21, 19], []),([33, 19], [(9, [106]), (10, [107]), (11, [108]), (12, [109]), (13, [110])]),([53, 4], [(8, [111]), (9, [112]), (10, [113]), (11, [114]), (12, [115]), (13, [116])]),([9, 4], [(8, [117]), (9, [118]), (10, [119]), (11, [120]), (12, [121])]),([30, 36, 18], [(8, [122]), (9, [123])]),([75, 36, 18, 1], [])]
theorem support30 : Certified choose → ∀ k, 20+k ≤ 30 → Row 30 k := by
  have ok : bandCheck choose 30 0 tests30 := by decide +kernel
  have sz : tests30.length = 11 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support30

private def tests31 : List Plan := [([47], []),([47], []),([47], []),([47], []),([47, 4], []),([47, 19, 34, 69], []),([12, 19, 73], [(9, [124]), (10, [125, 126, 127, 128, 129, 130, 131, 132]), (11, [133]), (12, [134])]),([44, 4], [(8, [135]), (9, [136]), (10, [137]), (11, [138]), (12, [139]), (13, [140])]),([78, 4], [(8, [141]), (9, [142]), (10, [143]), (11, [144]), (12, [145])]),([41, 59, 18], [(8, [146]), (9, [147])]),([11, 59, 18], []),([29, 59], [])]
theorem support31 : Certified choose → ∀ k, 20+k ≤ 31 → Row 31 k := by
  have ok : bandCheck choose 31 0 tests31 := by decide +kernel
  have sz : tests31.length = 12 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support31


end Erdos151.Cap21.Nested.Trio
