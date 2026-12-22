import Order67ThirteenHighTwelveDiscard131Data
import Order67ThirteenHighTwelveDiscardRefinement

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 32000
set_option maxHeartbeats 0
theorem discard_132_is_refinement : DiscardRefinement discardProfile131 (suppliedProfiles[132]?.getD default) discardTable131 := by decide +kernel
#print axioms discard_132_is_refinement
theorem discard_133_is_refinement : DiscardRefinement discardProfile131 (suppliedProfiles[133]?.getD default) discardTable131 := by decide +kernel
#print axioms discard_133_is_refinement
end Erdos151.Order67.RankTwelveProfile
