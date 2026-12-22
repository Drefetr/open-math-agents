import Order67ThirteenHighTwelveDiscardPlans
import Order67ThirteenHighTwelveSuppliedDegreeBank

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 32000
set_option maxHeartbeats 0
def discardProfile125 : Profile := ⟨3, #[0, 0, 0, 2048, 5120, 4608, 1280, 768, 192, 160, 80, 4104, 2096], #[8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9]⟩
def discardTable125 : DiscardTable := ⟨246,[(4,5903), (8,247)],[⟨246, 11, 54, 0⟩, ⟨250, 11, 114, 0⟩, ⟨252, 11, 116, 0⟩, ⟨2262, 11, 86, 0⟩, ⟨2278, 11, 102, 0⟩, ⟨2290, 11, 114, 0⟩, ⟨2292, 11, 116, 0⟩, ⟨2646, 11, 86, 0⟩, ⟨2838, 11, 150, 0⟩, ⟨3238, 11, 166, 0⟩, ⟨3366, 11, 102, 0⟩, ⟨3846, 11, 198, 0⟩, ⟨5894, 11, 54, 0⟩, ⟨5898, 11, 114, 0⟩, ⟨5900, 11, 116, 0⟩]⟩
theorem discard_profile_125_matches : suppliedProfiles[125]?.getD default=discardProfile125 := by rfl
theorem profile_125_discard_static : DiscardStatic discardProfile125 discardTable125 := by decide +kernel
#print axioms profile_125_discard_static
#print axioms discard_profile_125_matches
end Erdos151.Order67.RankTwelveProfile
