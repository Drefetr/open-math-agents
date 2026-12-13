import Order67ThirteenHighTwelveFourIsolateChecks

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000
private theorem part480 : FirstMarkInterval 480 483 :=
  first_mark_interval_of_picks 480 3 #[162, 10, 10] (by decide +kernel)
private theorem part483 : FirstMarkInterval 483 486 :=
  first_mark_interval_of_picks 483 3 #[10, 162, 10] (by decide +kernel)
private theorem part486 : FirstMarkInterval 486 489 :=
  first_mark_interval_of_picks 486 3 #[10, 163, 10] (by decide +kernel)
private theorem part489 : FirstMarkInterval 489 492 :=
  first_mark_interval_of_picks 489 3 #[10, 10, 10] (by decide +kernel)
private theorem part492 : FirstMarkInterval 492 495 :=
  first_mark_interval_of_picks 492 3 #[10, 10, 10] (by decide +kernel)
private theorem part495 : FirstMarkInterval 495 498 :=
  first_mark_interval_of_picks 495 3 #[10, 10, 10] (by decide +kernel)
private theorem part498 : FirstMarkInterval 498 501 :=
  first_mark_interval_of_picks 498 3 #[10, 10, 10] (by decide +kernel)
private theorem part501 : FirstMarkInterval 501 504 :=
  first_mark_interval_of_picks 501 3 #[2610, 10, 10] (by decide +kernel)
theorem first_mark_480_504 : FirstMarkInterval 480 504 :=
  (first_mark_intervals_join (first_mark_intervals_join (first_mark_intervals_join part480 part483) (first_mark_intervals_join part486 part489)) (first_mark_intervals_join (first_mark_intervals_join part492 part495) (first_mark_intervals_join part498 part501)))
#print axioms first_mark_480_504
end Erdos151.Order67.RankTwelveSupport
