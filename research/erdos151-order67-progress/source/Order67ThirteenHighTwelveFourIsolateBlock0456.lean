import Order67ThirteenHighTwelveFourIsolateChecks

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000
private theorem part456 : FirstMarkInterval 456 459 :=
  first_mark_interval_of_picks 456 3 #[10, 10, 10] (by decide +kernel)
private theorem part459 : FirstMarkInterval 459 462 :=
  first_mark_interval_of_picks 459 3 #[10, 10, 10] (by decide +kernel)
private theorem part462 : FirstMarkInterval 462 465 :=
  first_mark_interval_of_picks 462 3 #[10, 10, 10] (by decide +kernel)
private theorem part465 : FirstMarkInterval 465 468 :=
  first_mark_interval_of_picks 465 3 #[10, 10, 10] (by decide +kernel)
private theorem part468 : FirstMarkInterval 468 471 :=
  first_mark_interval_of_picks 468 3 #[10, 10, 10] (by decide +kernel)
private theorem part471 : FirstMarkInterval 471 474 :=
  first_mark_interval_of_picks 471 3 #[10, 10, 10] (by decide +kernel)
private theorem part474 : FirstMarkInterval 474 477 :=
  first_mark_interval_of_picks 474 3 #[10, 10, 10] (by decide +kernel)
private theorem part477 : FirstMarkInterval 477 480 :=
  first_mark_interval_of_picks 477 3 #[10, 10, 2610] (by decide +kernel)
theorem first_mark_456_480 : FirstMarkInterval 456 480 :=
  (first_mark_intervals_join (first_mark_intervals_join (first_mark_intervals_join part456 part459) (first_mark_intervals_join part462 part465)) (first_mark_intervals_join (first_mark_intervals_join part468 part471) (first_mark_intervals_join part474 part477)))
#print axioms first_mark_456_480
end Erdos151.Order67.RankTwelveSupport
