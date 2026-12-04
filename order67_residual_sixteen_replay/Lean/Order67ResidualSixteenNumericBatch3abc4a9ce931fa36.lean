import Order67ResidualRootPackedWidthOptions
import Order67ResidualRootTripleWidths

/-! Batched kernel checks. -/
namespace Erdos151.Order67
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem Order67ResidualSixteenS211N57CachedCheck0 :
    residualRootTripleWidthWitnessCheckWithOptions 8 7 #[6, 33, 65, 48, 72, 74, 52] 6277101735386703152033556252591221224735761190757565006647 113379904754063446484605396734027438853412806599109687270709542313524694351872 residualRootWidthOptions211 [([4, 0, 5, 4, 4, 3, 3], [2, 0, 3, 4, 5, 6], [])] = true := by
  decide +kernel

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem Order67ResidualSixteenS211N57CachedCheck1 :
    residualRootTripleWidthWitnessCheckWithOptions 8 7 #[6, 33, 65, 48, 72, 74, 52] 6277101735386703152033556252591221224735761190757565006647 113379904754063446484605396734027438853412806599109687270709542313524694351872 residualRootWidthOptions211 [([4, 4, 0, 4, 5, 0, 3], [4, 0, 1, 3, 6], [])] = true := by
  decide +kernel

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem Order67ResidualSixteenS211N57CachedCheck2 :
    residualRootTripleWidthWitnessCheckWithOptions 8 7 #[6, 33, 65, 48, 72, 74, 52] 6277101735386703152033556252591221224735761190757565006647 113379904754063446484605396734027438853412806599109687270709542313524694351872 residualRootWidthOptions211 [([5, 4, 4, 4, 4, 0, 0], [0, 1, 2, 3, 4], [])] = true := by
  decide +kernel

end Erdos151.Order67
