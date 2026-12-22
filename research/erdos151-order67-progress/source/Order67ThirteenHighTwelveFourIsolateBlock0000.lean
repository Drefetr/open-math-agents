import Order67ThirteenHighTwelveFourIsolateChecks

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000
private def picks : Array Nat := #[10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10]
theorem first_mark_0_24 : FirstMarkInterval 0 24 :=
  first_mark_interval_of_picks 0 24 picks (by decide +kernel)
#print axioms first_mark_0_24
end Erdos151.Order67.RankTwelveSupport
