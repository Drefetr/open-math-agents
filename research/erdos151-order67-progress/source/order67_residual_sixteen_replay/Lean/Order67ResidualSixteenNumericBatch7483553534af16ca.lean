import Order67ResidualRootPackedWidthOptions
import Order67ResidualRootTripleWidths

/-! Batched kernel checks. -/
namespace Erdos151.Order67
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem Order67ResidualSixteenS211N63CachedCheck0 :
    residualRootTripleWidthWitnessCheckWithOptions 8 7 #[10, 17, 96, 97, 98, 28, 28] 6277101735386703152033556252591221224735761190757565006647 113379904754063446484605396734027438853412806599109687270709542313524694351872 residualRootWidthOptions211 [([4, 5, 0, 0, 0, 3, 3], [1, 0, 5, 6], [])] = true := by
  decide +kernel

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem Order67ResidualSixteenS211N63CachedCheck1 :
    residualRootTripleWidthWitnessCheckWithOptions 8 7 #[10, 17, 96, 97, 98, 28, 28] 6277101735386703152033556252591221224735761190757565006647 113379904754063446484605396734027438853412806599109687270709542313524694351872 residualRootWidthOptions211 [([5, 5, 0, 3, 3, 0, 0], [0, 1, 3, 4], [])] = true := by
  decide +kernel

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem Order67ResidualSixteenS211N63CachedCheck2 :
    residualRootTripleWidthWitnessCheckWithOptions 8 7 #[10, 17, 96, 97, 98, 28, 28] 6277101735386703152033556252591221224735761190757565006647 113379904754063446484605396734027438853412806599109687270709542313524694351872 residualRootWidthOptions211 [([4, 5, 4, 0, 3, 3, 4], [1, 0, 2, 6, 4, 5], [])] = true := by
  decide +kernel

end Erdos151.Order67
