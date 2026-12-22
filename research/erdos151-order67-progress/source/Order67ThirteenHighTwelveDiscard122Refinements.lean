import Order67ThirteenHighTwelveDiscard122Data
import Order67ThirteenHighTwelveDiscardRefinement

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 32000
set_option maxHeartbeats 0
theorem discard_123_is_refinement : DiscardRefinement discardProfile122 (suppliedProfiles[123]?.getD default) discardTable122 := by decide +kernel
#print axioms discard_123_is_refinement
theorem discard_124_is_refinement : DiscardRefinement discardProfile122 (suppliedProfiles[124]?.getD default) discardTable122 := by decide +kernel
#print axioms discard_124_is_refinement
end Erdos151.Order67.RankTwelveProfile
