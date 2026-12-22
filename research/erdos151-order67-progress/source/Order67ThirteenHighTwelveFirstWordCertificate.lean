import Order67ThirteenHighTwelveWordScreen

/-! Numeric half of the first designated maximum replay. -/
namespace Erdos151.Order67.RankTwelveWord

def firstRows : Array Nat := #[512,0,0,0,0,7360,288,288,192,1,32,32,32]
def firstCaps : Array Nat := #[8,7,7,7,7,10,8,8,8,8,8,8,8]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem first_word_maximum_rejected : designatedMax firstRows firstCaps = false := by decide +kernel

#print axioms first_word_maximum_rejected
end Erdos151.Order67.RankTwelveWord
