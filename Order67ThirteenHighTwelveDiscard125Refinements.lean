import Order67ThirteenHighTwelveDiscard125Data
import Order67ThirteenHighTwelveDiscardRefinement

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 32000
set_option maxHeartbeats 0
theorem discard_126_is_refinement : DiscardRefinement discardProfile125 (suppliedProfiles[126]?.getD default) discardTable125 := by decide +kernel
#print axioms discard_126_is_refinement
theorem discard_127_is_refinement : DiscardRefinement discardProfile125 (suppliedProfiles[127]?.getD default) discardTable125 := by decide +kernel
#print axioms discard_127_is_refinement
end Erdos151.Order67.RankTwelveProfile
