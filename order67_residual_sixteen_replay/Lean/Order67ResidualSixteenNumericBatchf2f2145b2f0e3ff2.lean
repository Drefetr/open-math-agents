import Order67ResidualRootPackedWidthOptions
import Order67ResidualRootTripleWidths

/-! Batched kernel checks. -/
namespace Erdos151.Order67
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem Order67ResidualSixteenS215N76CachedCheck8 :
    residualRootTripleWidthWitnessCheckWithOptions 8 7 #[24, 40, 80, 67, 37, 82, 44] 6277101735386703152033556252591221224735761190757565006655 106142899176731184270239891312522777064822428070624114213270585184786636079104 residualRootWidthOptions215 [([5, 4, 5, 3, 3, 4, 3], [0, 2, 1, 5, 3, 4, 6], [])] = true := by
  decide +kernel

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem Order67ResidualSixteenS215N76CachedCheck9 :
    residualRootTripleWidthWitnessCheckWithOptions 8 7 #[24, 40, 80, 67, 37, 82, 44] 6277101735386703152033556252591221224735761190757565006655 106142899176731184270239891312522777064822428070624114213270585184786636079104 residualRootWidthOptions215 [([5, 4, 4, 3, 3, 3, 4], [0, 1, 2, 6, 3, 4, 5], [])] = true := by
  decide +kernel

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem Order67ResidualSixteenS215N76CachedCheck10 :
    residualRootTripleWidthWitnessCheckWithOptions 8 7 #[24, 40, 80, 67, 37, 82, 44] 6277101735386703152033556252591221224735761190757565006655 106142899176731184270239891312522777064822428070624114213270585184786636079104 residualRootWidthOptions215 [([5, 4, 5, 3, 3, 0, 4], [0, 2, 1, 6, 3, 4], [])] = true := by
  decide +kernel

end Erdos151.Order67
