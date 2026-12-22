import Order67ThirteenHighTwelveFourIsolateChecks

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000
private theorem part384 : FirstMarkInterval 384 387 :=
  first_mark_interval_of_picks 384 3 #[10, 10, 10] (by decide +kernel)
private theorem part387 : FirstMarkInterval 387 390 :=
  first_mark_interval_of_picks 387 3 #[10, 10, 10] (by decide +kernel)
private theorem part390 : FirstMarkInterval 390 393 :=
  first_mark_interval_of_picks 390 3 #[10, 10, 10] (by decide +kernel)
private theorem part393 : FirstMarkInterval 393 396 :=
  first_mark_interval_of_picks 393 3 #[10, 10, 10] (by decide +kernel)
private theorem part396 : FirstMarkInterval 396 399 :=
  first_mark_interval_of_picks 396 3 #[10, 10, 10] (by decide +kernel)
private theorem part399 : FirstMarkInterval 399 402 :=
  first_mark_interval_of_picks 399 3 #[10, 10, 10] (by decide +kernel)
private theorem part402 : FirstMarkInterval 402 405 :=
  first_mark_interval_of_picks 402 3 #[10, 10, 10] (by decide +kernel)
private theorem part405 : FirstMarkInterval 405 408 :=
  first_mark_interval_of_picks 405 3 #[10, 10, 10] (by decide +kernel)
theorem first_mark_384_408 : FirstMarkInterval 384 408 :=
  (first_mark_intervals_join (first_mark_intervals_join (first_mark_intervals_join part384 part387) (first_mark_intervals_join part390 part393)) (first_mark_intervals_join (first_mark_intervals_join part396 part399) (first_mark_intervals_join part402 part405)))
#print axioms first_mark_384_408
end Erdos151.Order67.RankTwelveSupport
