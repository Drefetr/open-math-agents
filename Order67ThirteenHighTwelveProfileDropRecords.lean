import Order67ThirteenHighTwelveSuppliedDegreeBank
import Order67ThirteenHighTwelveProfileDropScan

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 32000
set_option maxHeartbeats 0

def profile107 : Profile := ⟨3, #[0, 0, 0, 5120, 2560, 4352, 4224, 2112, 2080, 1040, 520, 400, 104], #[8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9]⟩
def columns107 : List (Nat × Nat) := [(3,5527), (4,2671)]
theorem matches_profile107 : (suppliedProfiles[107]?.getD default) = profile107 := by rfl
#print axioms matches_profile107

def profile108 : Profile := ⟨3, #[0, 0, 0, 2048, 5120, 5120, 4608, 2304, 640, 320, 48, 136, 112], #[8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9]⟩
def columns108 : List (Nat × Nat) := [(4,5775), (7,2423)]
theorem matches_profile108 : (suppliedProfiles[108]?.getD default) = profile108 := by rfl
#print axioms matches_profile108

def profile109 : Profile := ⟨3, #[0, 0, 0, 2048, 5120, 4608, 4224, 2112, 1536, 288, 272, 136, 112], #[8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9]⟩
def columns109 : List (Nat × Nat) := [(4,5775), (7,2423)]
theorem matches_profile109 : (suppliedProfiles[109]?.getD default) = profile109 := by rfl
#print axioms matches_profile109

def profile116 : Profile := ⟨3, #[0, 0, 0, 5120, 5120, 2560, 2560, 4352, 2176, 96, 24, 352, 152], #[8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9]⟩
def columns116 : List (Nat × Nat) := [(3,5479), (5,2719)]
theorem matches_profile116 : (suppliedProfiles[116]?.getD default) = profile116 := by rfl
#print axioms matches_profile116

def profile119 : Profile := ⟨3, #[0, 0, 0, 5120, 4608, 2304, 2176, 1088, 544, 272, 136, 4192, 2072], #[8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9]⟩
def columns119 : List (Nat × Nat) := [(3,5735), (5,2463)]
theorem matches_profile119 : (suppliedProfiles[119]?.getD default) = profile119 := by rfl
#print axioms matches_profile119

def profile120 : Profile := ⟨3, #[0, 0, 0, 4160, 4128, 2064, 2056, 1536, 1536, 384, 384, 4192, 2072], #[8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9]⟩
def columns120 : List (Nat × Nat) := [(3,4199), (5,2079), (7,1543), (9,391)]
theorem matches_profile120 : (suppliedProfiles[120]?.getD default) = profile120 := by rfl
#print axioms matches_profile120

def profile121 : Profile := ⟨3, #[0, 0, 0, 5120, 2560, 4160, 2080, 1280, 640, 272, 136, 4176, 2088], #[8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9]⟩
def columns121 : List (Nat × Nat) := [(3,5463), (4,2735)]
theorem matches_profile121 : (suppliedProfiles[121]?.getD default) = profile121 := by rfl
#print axioms matches_profile121
end Erdos151.Order67.RankTwelveProfile
