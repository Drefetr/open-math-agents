import Order67ResidualRootPackedWidthOptions
import Order67ResidualRootTripleWidths

/-! Batched kernel checks. -/
namespace Erdos151.Order67
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem Order67ResidualSixteenS215N57CachedCheck3 :
    residualRootTripleWidthWitnessCheckWithOptions 8 7 #[6, 33, 65, 48, 72, 74, 52] 6277101735386703152033556252591221224735761190757565006655 106142899176731184270239891312522777064822428070624114213270585184786636079104 residualRootWidthOptions215 [([5, 4, 4, 4, 5, 0, 0], [0, 4, 1, 2, 3], [])] = true := by
  decide +kernel

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem Order67ResidualSixteenS215N57CachedCheck4 :
    residualRootTripleWidthWitnessCheckWithOptions 8 7 #[6, 33, 65, 48, 72, 74, 52] 6277101735386703152033556252591221224735761190757565006655 106142899176731184270239891312522777064822428070624114213270585184786636079104 residualRootWidthOptions215 [([4, 4, 5, 4, 4, 3, 0], [2, 0, 1, 3, 4, 5], [])] = true := by
  decide +kernel

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem Order67ResidualSixteenS215N57CachedCheck5 :
    residualRootTripleWidthWitnessCheckWithOptions 8 7 #[6, 33, 65, 48, 72, 74, 52] 6277101735386703152033556252591221224735761190757565006655 106142899176731184270239891312522777064822428070624114213270585184786636079104 residualRootWidthOptions215 [([4, 5, 5, 4, 4, 3, 0], [1, 2, 0, 3, 4, 5], [])] = true := by
  decide +kernel

end Erdos151.Order67
