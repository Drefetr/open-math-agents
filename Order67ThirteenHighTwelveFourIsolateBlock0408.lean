import Order67ThirteenHighTwelveFourIsolateChecks

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000
private theorem part408 : FirstMarkInterval 408 411 :=
  first_mark_interval_of_picks 408 3 #[10, 10, 10] (by decide +kernel)
private theorem part411 : FirstMarkInterval 411 414 :=
  first_mark_interval_of_picks 411 3 #[10, 10, 10] (by decide +kernel)
private theorem part414 : FirstMarkInterval 414 417 :=
  first_mark_interval_of_picks 414 3 #[10, 10, 10] (by decide +kernel)
private theorem part417 : FirstMarkInterval 417 420 :=
  first_mark_interval_of_picks 417 3 #[10, 10, 10] (by decide +kernel)
private theorem part420 : FirstMarkInterval 420 423 :=
  first_mark_interval_of_picks 420 3 #[10, 10, 10] (by decide +kernel)
private theorem part423 : FirstMarkInterval 423 426 :=
  first_mark_interval_of_picks 423 3 #[10, 10, 10] (by decide +kernel)
private theorem part426 : FirstMarkInterval 426 429 :=
  first_mark_interval_of_picks 426 3 #[10, 10, 10] (by decide +kernel)
private theorem part429 : FirstMarkInterval 429 432 :=
  first_mark_interval_of_picks 429 3 #[10, 10, 10] (by decide +kernel)
theorem first_mark_408_432 : FirstMarkInterval 408 432 :=
  (first_mark_intervals_join (first_mark_intervals_join (first_mark_intervals_join part408 part411) (first_mark_intervals_join part414 part417)) (first_mark_intervals_join (first_mark_intervals_join part420 part423) (first_mark_intervals_join part426 part429)))
#print axioms first_mark_408_432
end Erdos151.Order67.RankTwelveSupport
