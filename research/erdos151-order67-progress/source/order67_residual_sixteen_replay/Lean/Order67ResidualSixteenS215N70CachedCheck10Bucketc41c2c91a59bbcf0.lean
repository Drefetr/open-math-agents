import Order67ResidualRootTripleWidths
import Order67ResidualRootPackedWidthOptions

/-! Kernel checks for a finite first-row mask partition. -/
namespace Erdos151.Order67
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem Order67ResidualSixteenS215N70CachedCheck10Bucketc41c2c91a59bbcf0 :
    residualRootTripleWidthBucketCheck 8 7 #[16, 36, 66, 96, 97, 26, 28] 6277101735386703152033556252591221224735761190757565006655 106142899176731184270239891312522777064822428070624114213270585184786636079104 residualRootWidthOptions215 ([5, 4, 4, 4, 3, 3, 4], [0, 1, 2, 3, 6, 4, 5], []) [186, 205, 242] = true := by
  decide +kernel

end Erdos151.Order67
