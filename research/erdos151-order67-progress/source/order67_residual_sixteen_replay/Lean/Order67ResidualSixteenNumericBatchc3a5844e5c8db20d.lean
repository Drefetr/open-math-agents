import Order67ResidualRootPackedWidthOptions
import Order67ResidualRootTripleWidths

/-! Batched kernel checks. -/
namespace Erdos151.Order67
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem Order67ResidualSixteenS215N56CachedCheck3 :
    residualRootTripleWidthWitnessCheckWithOptions 8 7 #[6, 25, 97, 98, 98, 28, 28] 6277101735386703152033556252591221224735761190757565006655 106142899176731184270239891312522777064822428070624114213270585184786636079104 residualRootWidthOptions215 [([5, 3, 4, 0, 0, 3, 4], [0, 2, 6, 1, 5], [])] = true := by
  decide +kernel

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem Order67ResidualSixteenS215N56CachedCheck4 :
    residualRootTripleWidthWitnessCheckWithOptions 8 7 #[6, 25, 97, 98, 98, 28, 28] 6277101735386703152033556252591221224735761190757565006655 106142899176731184270239891312522777064822428070624114213270585184786636079104 residualRootWidthOptions215 [([5, 3, 3, 3, 4, 3, 4], [0, 4, 6, 1, 2, 3, 5], [])] = true := by
  decide +kernel

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem Order67ResidualSixteenS215N56CachedCheck5 :
    residualRootTripleWidthWitnessCheckWithOptions 8 7 #[6, 25, 97, 98, 98, 28, 28] 6277101735386703152033556252591221224735761190757565006655 106142899176731184270239891312522777064822428070624114213270585184786636079104 residualRootWidthOptions215 [([5, 3, 3, 3, 4, 4, 4], [0, 4, 5, 6, 1, 2, 3], [])] = true := by
  decide +kernel

end Erdos151.Order67
