import Order67ResidualRootPackedWidthOptions
import Order67ResidualRootTripleWidths

/-! Batched kernel checks. -/
namespace Erdos151.Order67
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem Order67ResidualSixteenS215N63CachedCheck0 :
    residualRootTripleWidthWitnessCheckWithOptions 8 7 #[10, 17, 96, 97, 98, 28, 28] 6277101735386703152033556252591221224735761190757565006655 106142899176731184270239891312522777064822428070624114213270585184786636079104 residualRootWidthOptions215 [([4, 5, 0, 0, 0, 3, 3], [1, 0, 5, 6], [])] = true := by
  decide +kernel

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem Order67ResidualSixteenS215N63CachedCheck1 :
    residualRootTripleWidthWitnessCheckWithOptions 8 7 #[10, 17, 96, 97, 98, 28, 28] 6277101735386703152033556252591221224735761190757565006655 106142899176731184270239891312522777064822428070624114213270585184786636079104 residualRootWidthOptions215 [([5, 5, 0, 3, 3, 0, 0], [0, 1, 3, 4], [])] = true := by
  decide +kernel

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem Order67ResidualSixteenS215N63CachedCheck2 :
    residualRootTripleWidthWitnessCheckWithOptions 8 7 #[10, 17, 96, 97, 98, 28, 28] 6277101735386703152033556252591221224735761190757565006655 106142899176731184270239891312522777064822428070624114213270585184786636079104 residualRootWidthOptions215 [([4, 5, 5, 3, 3, 0, 4], [1, 2, 0, 6, 3, 4], [])] = true := by
  decide +kernel

end Erdos151.Order67
