import Order67ThirteenHighTwelveDiscardPlans
import Order67ThirteenHighTwelveSuppliedDegreeBank

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 32000
set_option maxHeartbeats 0
def discardProfile128 : Profile := ⟨3, #[0, 0, 0, 4096, 2560, 2560, 1280, 1280, 192, 48, 4288, 4144, 3080], #[8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9]⟩
def discardTable128 : DiscardTable := ⟨62,[(4,2767), (6,1343)],[⟨246, 11, 54, 0⟩, ⟨250, 11, 58, 0⟩, ⟨252, 11, 60, 0⟩, ⟨1334, 11, 54, 0⟩, ⟨1338, 11, 58, 0⟩, ⟨1340, 11, 60, 0⟩, ⟨2758, 11, 54, 0⟩, ⟨2762, 11, 58, 0⟩, ⟨2764, 11, 60, 0⟩, ⟨3846, 11, 54, 0⟩]⟩
theorem discard_profile_128_matches : suppliedProfiles[128]?.getD default=discardProfile128 := by rfl
theorem profile_128_discard_static : DiscardStatic discardProfile128 discardTable128 := by decide +kernel
#print axioms profile_128_discard_static
#print axioms discard_profile_128_matches
end Erdos151.Order67.RankTwelveProfile
