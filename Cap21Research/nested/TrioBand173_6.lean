import TrioTables173
import TrioSelector173

namespace Erdos151.Cap21.Nested.Trio
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def tests32 : List Plan := [([47], []),([47], []),([47], []),([47], []),([47, 4], []),([47, 19, 69], []),([12, 19, 69, 67], [(10, [148])]),([44, 4, 72], [(9, [149, 150, 151, 152, 153, 154]), (10, [155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169]), (11, [170, 171, 172, 173, 174, 175]), (12, [176, 177, 178, 179, 180, 181, 182, 183, 184])]),([81, 7, 4], [(8, [185]), (9, [186, 187, 188, 189, 190, 191, 192, 193, 194, 195]), (10, [196]), (11, [197]), (12, [198])]),([64, 7, 29], [(8, [199]), (9, [200])]),([11, 7, 29], []),([29, 59], []),([29, 59], [])]
theorem support32 : Certified choose → ∀ k, 20+k ≤ 32 → Row 32 k := by
  have ok : bandCheck choose 32 0 tests32 := by decide +kernel
  have sz : tests32.length = 13 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support32

private def tests33 : List Plan := [([47], []),([47], []),([47], []),([47, 4], []),([34, 4], []),([34, 19], []),([34, 19, 23], []),([50, 4, 38, 65], [(10, [201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216]), (11, [217])]),([70, 7, 49], [(9, [218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235]), (10, [236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249]), (11, [250, 251, 252, 253, 254, 255, 256, 257, 258, 259])]),([22, 7, 48], [(9, [260])]),([54, 7, 48], []),([11, 7, 29], []),([29, 7], []),([29, 7], [])]
theorem support33 : Certified choose → ∀ k, 20+k ≤ 33 → Row 33 k := by
  have ok : bandCheck choose 33 0 tests33 := by decide +kernel
  have sz : tests33.length = 14 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support33


end Erdos151.Cap21.Nested.Trio
