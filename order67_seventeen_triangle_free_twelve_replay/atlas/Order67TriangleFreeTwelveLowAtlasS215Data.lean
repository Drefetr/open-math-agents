import Order67TriangleFreeTwelveLowAtlasWitnesses

/-! Labeled rooted cut witnesses. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace TriangleFreeTwelveS215

abbrev far := atlasLevel8Rows[215]?.getD #[]
abbrev outside := #[240, 204, 170, 86, 105, 149, 27, 39]
abbrev budget : Nat := 6

abbrev rows : List TriangleFreeTwelveCutWitness := []

end TriangleFreeTwelveS215
end Erdos151.Order67
