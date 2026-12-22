import Order67ThirteenHighTwelveDiscardPlans
import Order67ThirteenHighTwelveSuppliedDegreeBank

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 32000
set_option maxHeartbeats 0
def discardProfile118 : Profile := ⟨3, #[0, 0, 0, 5120, 5120, 2560, 2304, 768, 192, 160, 24, 4192, 2072], #[8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9]⟩
def discardTable118 : DiscardTable := ⟨254,[(3,5351), (5,2847)],[⟨126, 11, 30, 0⟩, ⟨190, 11, 30, 0⟩, ⟨222, 11, 30, 0⟩, ⟨238, 11, 102, 0⟩, ⟨246, 11, 102, 0⟩, ⟨250, 11, 226, 1⟩, ⟨252, 11, 228, 1⟩, ⟨254, 12, 230, 0⟩, ⟨318, 11, 30, 0⟩, ⟨606, 11, 30, 0⟩, ⟨798, 11, 30, 0⟩, ⟨1254, 11, 102, 0⟩, ⟨2830, 11, 102, 0⟩, ⟨2838, 11, 102, 0⟩, ⟨2842, 11, 226, 0⟩, ⟨2844, 11, 228, 0⟩, ⟨3846, 11, 102, 0⟩, ⟨5286, 11, 30, 0⟩, ⟨5318, 11, 30, 0⟩, ⟨5346, 11, 226, 0⟩, ⟨5348, 11, 228, 0⟩, ⟨5414, 11, 30, 0⟩, ⟨5702, 11, 30, 0⟩, ⟨5894, 11, 30, 0⟩]⟩
theorem discard_profile_118_matches : suppliedProfiles[118]?.getD default=discardProfile118 := by rfl
theorem profile_118_discard_static : DiscardStatic discardProfile118 discardTable118 := by decide +kernel
#print axioms profile_118_discard_static
#print axioms discard_profile_118_matches
end Erdos151.Order67.RankTwelveProfile
