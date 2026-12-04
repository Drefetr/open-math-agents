import Order67ResidualRootPackedWidthOptions
import Order67ResidualRootTripleWidths

/-! Batched kernel checks. -/
namespace Erdos151.Order67
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem Order67ResidualSixteenS215N88CachedCheck0 :
    residualRootTripleWidthWitnessCheckWithOptions 8 7 #[34, 65, 40, 68, 96, 21, 26] 6277101735386703152033556252591221224735761190757565006655 106142899176731184270239891312522777064822428070624114213270585184786636079104 residualRootWidthOptions215 [([4, 4, 4, 5, 4, 0, 3], [3, 0, 1, 2, 4, 6], [])] = true := by
  decide +kernel

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem Order67ResidualSixteenS215N88CachedCheck1 :
    residualRootTripleWidthWitnessCheckWithOptions 8 7 #[34, 65, 40, 68, 96, 21, 26] 6277101735386703152033556252591221224735761190757565006655 106142899176731184270239891312522777064822428070624114213270585184786636079104 residualRootWidthOptions215 [([5, 4, 5, 4, 0, 3, 0], [0, 2, 1, 3, 5], [])] = true := by
  decide +kernel

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem Order67ResidualSixteenS215N88CachedCheck2 :
    residualRootTripleWidthWitnessCheckWithOptions 8 7 #[34, 65, 40, 68, 96, 21, 26] 6277101735386703152033556252591221224735761190757565006655 106142899176731184270239891312522777064822428070624114213270585184786636079104 residualRootWidthOptions215 [([4, 4, 5, 4, 5, 3, 0], [2, 4, 0, 1, 3, 5], [])] = true := by
  decide +kernel

end Erdos151.Order67
