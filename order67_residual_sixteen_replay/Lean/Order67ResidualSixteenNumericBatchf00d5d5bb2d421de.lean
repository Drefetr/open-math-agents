import Order67ResidualRootPackedWidthOptions
import Order67ResidualRootTripleWidths

/-! Batched kernel checks. -/
namespace Erdos151.Order67
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem Order67ResidualSixteenS211N76CachedCheck0 :
    residualRootTripleWidthWitnessCheckWithOptions 8 7 #[24, 40, 80, 67, 37, 82, 44] 6277101735386703152033556252591221224735761190757565006647 113379904754063446484605396734027438853412806599109687270709542313524694351872 residualRootWidthOptions211 [([5, 0, 4, 3, 0, 3, 0], [0, 2, 3, 5], [(0, 2, 5), (2, 3, 5)])] = true := by
  decide +kernel

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem Order67ResidualSixteenS211N76CachedCheck1 :
    residualRootTripleWidthWitnessCheckWithOptions 8 7 #[24, 40, 80, 67, 37, 82, 44] 6277101735386703152033556252591221224735761190757565006647 113379904754063446484605396734027438853412806599109687270709542313524694351872 residualRootWidthOptions211 [([4, 0, 4, 3, 0, 3, 0], [0, 2, 3, 5], [(0, 2, 5), (2, 3, 5)])] = true := by
  decide +kernel

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem Order67ResidualSixteenS211N76CachedCheck2 :
    residualRootTripleWidthWitnessCheckWithOptions 8 7 #[24, 40, 80, 67, 37, 82, 44] 6277101735386703152033556252591221224735761190757565006647 113379904754063446484605396734027438853412806599109687270709542313524694351872 residualRootWidthOptions211 [([4, 4, 5, 3, 4, 3, 3], [2, 0, 1, 4, 3, 5, 6], [])] = true := by
  decide +kernel

end Erdos151.Order67
