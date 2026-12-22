import Order67ThirteenHighTwelveFourIsolateChecks

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000
private theorem part432 : FirstMarkInterval 432 435 :=
  first_mark_interval_of_picks 432 3 #[10, 10, 10] (by decide +kernel)
private theorem part435 : FirstMarkInterval 435 438 :=
  first_mark_interval_of_picks 435 3 #[10, 10, 10] (by decide +kernel)
private theorem part438 : FirstMarkInterval 438 441 :=
  first_mark_interval_of_picks 438 3 #[10, 10, 10] (by decide +kernel)
private theorem part441 : FirstMarkInterval 441 444 :=
  first_mark_interval_of_picks 441 3 #[10, 10, 10] (by decide +kernel)
private theorem part444 : FirstMarkInterval 444 447 :=
  first_mark_interval_of_picks 444 3 #[10, 10, 10] (by decide +kernel)
private theorem part447 : FirstMarkInterval 447 450 :=
  first_mark_interval_of_picks 447 3 #[10, 10, 10] (by decide +kernel)
private theorem part450 : FirstMarkInterval 450 453 :=
  first_mark_interval_of_picks 450 3 #[10, 10, 10] (by decide +kernel)
private theorem part453 : FirstMarkInterval 453 456 :=
  first_mark_interval_of_picks 453 3 #[10, 10, 10] (by decide +kernel)
theorem first_mark_432_456 : FirstMarkInterval 432 456 :=
  (first_mark_intervals_join (first_mark_intervals_join (first_mark_intervals_join part432 part435) (first_mark_intervals_join part438 part441)) (first_mark_intervals_join (first_mark_intervals_join part444 part447) (first_mark_intervals_join part450 part453)))
#print axioms first_mark_432_456
end Erdos151.Order67.RankTwelveSupport
