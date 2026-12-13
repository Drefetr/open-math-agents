import Order67ThirteenHighTwelveDiscardPlans
import Order67ThirteenHighTwelveSuppliedDegreeBank

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 32000
set_option maxHeartbeats 0
def discardProfile131 : Profile := ⟨3, #[0, 0, 0, 4096, 2560, 1280, 2176, 1088, 544, 272, 4256, 4176, 3080], #[8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9]⟩
def discardTable131 : DiscardTable := ⟨382,[(4,2735), (5,1375)],[⟨1366, 11, 86, 0⟩, ⟨1370, 11, 90, 0⟩, ⟨1372, 11, 92, 0⟩, ⟨2726, 11, 86, 0⟩, ⟨2730, 11, 90, 0⟩, ⟨2732, 11, 92, 0⟩, ⟨4502, 11, 278, 0⟩, ⟨4710, 11, 294, 0⟩]⟩
theorem discard_profile_131_matches : suppliedProfiles[131]?.getD default=discardProfile131 := by rfl
theorem profile_131_discard_static : DiscardStatic discardProfile131 discardTable131 := by decide +kernel
#print axioms profile_131_discard_static
#print axioms discard_profile_131_matches
end Erdos151.Order67.RankTwelveProfile
