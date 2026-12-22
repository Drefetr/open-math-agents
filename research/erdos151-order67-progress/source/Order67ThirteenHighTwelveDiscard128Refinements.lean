import Order67ThirteenHighTwelveDiscard128Data
import Order67ThirteenHighTwelveDiscardRefinement

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 32000
set_option maxHeartbeats 0
theorem discard_129_is_refinement : DiscardRefinement discardProfile128 (suppliedProfiles[129]?.getD default) discardTable128 := by decide +kernel
#print axioms discard_129_is_refinement
theorem discard_130_is_refinement : DiscardRefinement discardProfile128 (suppliedProfiles[130]?.getD default) discardTable128 := by decide +kernel
#print axioms discard_130_is_refinement
end Erdos151.Order67.RankTwelveProfile
