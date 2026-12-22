import Order67ThirteenHighTwelveFourIsolateChecks

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000
private theorem part336 : FirstMarkInterval 336 339 :=
  first_mark_interval_of_picks 336 3 #[10, 10, 10] (by decide +kernel)
private theorem part339 : FirstMarkInterval 339 342 :=
  first_mark_interval_of_picks 339 3 #[10, 10, 10] (by decide +kernel)
private theorem part342 : FirstMarkInterval 342 345 :=
  first_mark_interval_of_picks 342 3 #[10, 10, 10] (by decide +kernel)
private theorem part345 : FirstMarkInterval 345 348 :=
  first_mark_interval_of_picks 345 3 #[10, 10, 10] (by decide +kernel)
private theorem part348 : FirstMarkInterval 348 351 :=
  first_mark_interval_of_picks 348 3 #[10, 10, 10] (by decide +kernel)
private theorem part351 : FirstMarkInterval 351 354 :=
  first_mark_interval_of_picks 351 3 #[10, 10, 10] (by decide +kernel)
private theorem part354 : FirstMarkInterval 354 357 :=
  first_mark_interval_of_picks 354 3 #[10, 162, 10] (by decide +kernel)
private theorem part357 : FirstMarkInterval 357 360 :=
  first_mark_interval_of_picks 357 3 #[10, 10, 10] (by decide +kernel)
theorem first_mark_336_360 : FirstMarkInterval 336 360 :=
  (first_mark_intervals_join (first_mark_intervals_join (first_mark_intervals_join part336 part339) (first_mark_intervals_join part342 part345)) (first_mark_intervals_join (first_mark_intervals_join part348 part351) (first_mark_intervals_join part354 part357)))
#print axioms first_mark_336_360
end Erdos151.Order67.RankTwelveSupport
