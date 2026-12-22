import Order67ResidualRootPackedWidthOptions
import Order67ResidualRootTripleWidths

/-! Batched kernel checks. -/
namespace Erdos151.Order67
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem Order67ResidualSixteenS211N63CachedCheck3 :
    residualRootTripleWidthWitnessCheckWithOptions 8 7 #[10, 17, 96, 97, 98, 28, 28] 6277101735386703152033556252591221224735761190757565006647 113379904754063446484605396734027438853412806599109687270709542313524694351872 residualRootWidthOptions211 [([4, 4, 5, 0, 0, 3, 3], [2, 0, 1, 5, 6], [])] = true := by
  decide +kernel

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem Order67ResidualSixteenS211N63CachedCheck4 :
    residualRootTripleWidthWitnessCheckWithOptions 8 7 #[10, 17, 96, 97, 98, 28, 28] 6277101735386703152033556252591221224735761190757565006647 113379904754063446484605396734027438853412806599109687270709542313524694351872 residualRootWidthOptions211 [([4, 4, 5, 0, 0, 3, 4], [2, 0, 1, 6, 5], [])] = true := by
  decide +kernel

end Erdos151.Order67
