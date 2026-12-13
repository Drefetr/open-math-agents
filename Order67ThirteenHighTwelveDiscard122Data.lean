import Order67ThirteenHighTwelveDiscardPlans
import Order67ThirteenHighTwelveSuppliedDegreeBank

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 32000
set_option maxHeartbeats 0
def discardProfile122 : Profile := ⟨3, #[0, 0, 0, 2048, 5120, 5120, 768, 768, 192, 192, 48, 4104, 2096], #[8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9]⟩
def discardTable122 : DiscardTable := ⟨502,[(4,5135), (6,775), (8,199), (10,55)],[⟨246, 11, 54, 0⟩, ⟨250, 11, 450, 0⟩, ⟨252, 11, 452, 0⟩, ⟨822, 11, 54, 0⟩, ⟨826, 11, 450, 0⟩, ⟨828, 11, 452, 0⟩, ⟨2262, 11, 198, 0⟩, ⟨2278, 11, 198, 0⟩, ⟨2290, 11, 450, 0⟩, ⟨2292, 11, 452, 0⟩, ⟨2838, 11, 198, 0⟩, ⟨2854, 11, 198, 0⟩, ⟨2866, 11, 450, 0⟩, ⟨2868, 11, 452, 0⟩, ⟨3270, 11, 198, 0⟩, ⟨3846, 11, 198, 0⟩, ⟨5318, 11, 54, 0⟩, ⟨5322, 11, 450, 0⟩, ⟨5324, 11, 452, 0⟩, ⟨5894, 11, 54, 0⟩, ⟨5898, 11, 450, 0⟩, ⟨5900, 11, 452, 0⟩]⟩
theorem discard_profile_122_matches : suppliedProfiles[122]?.getD default=discardProfile122 := by rfl
theorem profile_122_discard_static : DiscardStatic discardProfile122 discardTable122 := by decide +kernel
#print axioms profile_122_discard_static
#print axioms discard_profile_122_matches
end Erdos151.Order67.RankTwelveProfile
