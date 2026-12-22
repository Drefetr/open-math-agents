import Order67ThirteenHighTwelveFourIsolateChecks

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000
private theorem part360 : FirstMarkInterval 360 363 :=
  first_mark_interval_of_picks 360 3 #[10, 10, 10] (by decide +kernel)
private theorem part363 : FirstMarkInterval 363 366 :=
  first_mark_interval_of_picks 363 3 #[10, 10, 10] (by decide +kernel)
private theorem part366 : FirstMarkInterval 366 369 :=
  first_mark_interval_of_picks 366 3 #[10, 10, 10] (by decide +kernel)
private theorem part369 : FirstMarkInterval 369 372 :=
  first_mark_interval_of_picks 369 3 #[10, 10, 10] (by decide +kernel)
private theorem part372 : FirstMarkInterval 372 375 :=
  first_mark_interval_of_picks 372 3 #[10, 10, 10] (by decide +kernel)
private theorem part375 : FirstMarkInterval 375 378 :=
  first_mark_interval_of_picks 375 3 #[10, 10, 10] (by decide +kernel)
private theorem part378 : FirstMarkInterval 378 381 :=
  first_mark_interval_of_picks 378 3 #[10, 10, 10] (by decide +kernel)
private theorem part381 : FirstMarkInterval 381 384 :=
  first_mark_interval_of_picks 381 3 #[10, 10, 10] (by decide +kernel)
theorem first_mark_360_384 : FirstMarkInterval 360 384 :=
  (first_mark_intervals_join (first_mark_intervals_join (first_mark_intervals_join part360 part363) (first_mark_intervals_join part366 part369)) (first_mark_intervals_join (first_mark_intervals_join part372 part375) (first_mark_intervals_join part378 part381)))
#print axioms first_mark_360_384
end Erdos151.Order67.RankTwelveSupport
