import Order67ThirteenHighTwelveFourIsolateChecks

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000
private theorem part312 : FirstMarkInterval 312 315 :=
  first_mark_interval_of_picks 312 3 #[10, 10, 10] (by decide +kernel)
private theorem part315 : FirstMarkInterval 315 318 :=
  first_mark_interval_of_picks 315 3 #[10, 10, 10] (by decide +kernel)
private theorem part318 : FirstMarkInterval 318 321 :=
  first_mark_interval_of_picks 318 3 #[10, 10, 10] (by decide +kernel)
private theorem part321 : FirstMarkInterval 321 324 :=
  first_mark_interval_of_picks 321 3 #[10, 10, 10] (by decide +kernel)
private theorem part324 : FirstMarkInterval 324 327 :=
  first_mark_interval_of_picks 324 3 #[10, 10, 10] (by decide +kernel)
private theorem part327 : FirstMarkInterval 327 330 :=
  first_mark_interval_of_picks 327 3 #[10, 10, 10] (by decide +kernel)
private theorem part330 : FirstMarkInterval 330 333 :=
  first_mark_interval_of_picks 330 3 #[10, 10, 10] (by decide +kernel)
private theorem part333 : FirstMarkInterval 333 336 :=
  first_mark_interval_of_picks 333 3 #[10, 10, 10] (by decide +kernel)
theorem first_mark_312_336 : FirstMarkInterval 312 336 :=
  (first_mark_intervals_join (first_mark_intervals_join (first_mark_intervals_join part312 part315) (first_mark_intervals_join part318 part321)) (first_mark_intervals_join (first_mark_intervals_join part324 part327) (first_mark_intervals_join part330 part333)))
#print axioms first_mark_312_336
end Erdos151.Order67.RankTwelveSupport
