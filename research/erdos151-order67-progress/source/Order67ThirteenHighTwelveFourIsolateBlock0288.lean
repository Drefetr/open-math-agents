import Order67ThirteenHighTwelveFourIsolateChecks

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000
private theorem part288 : FirstMarkInterval 288 291 :=
  first_mark_interval_of_picks 288 3 #[10, 10, 10] (by decide +kernel)
private theorem part291 : FirstMarkInterval 291 294 :=
  first_mark_interval_of_picks 291 3 #[10, 10, 10] (by decide +kernel)
private theorem part294 : FirstMarkInterval 294 297 :=
  first_mark_interval_of_picks 294 3 #[10, 10, 10] (by decide +kernel)
private theorem part297 : FirstMarkInterval 297 300 :=
  first_mark_interval_of_picks 297 3 #[10, 162, 162] (by decide +kernel)
private theorem part300 : FirstMarkInterval 300 303 :=
  first_mark_interval_of_picks 300 3 #[10, 162, 10] (by decide +kernel)
private theorem part303 : FirstMarkInterval 303 306 :=
  first_mark_interval_of_picks 303 3 #[10, 10, 10] (by decide +kernel)
private theorem part306 : FirstMarkInterval 306 309 :=
  first_mark_interval_of_picks 306 3 #[10, 10, 10] (by decide +kernel)
private theorem part309 : FirstMarkInterval 309 312 :=
  first_mark_interval_of_picks 309 3 #[10, 10, 10] (by decide +kernel)
theorem first_mark_288_312 : FirstMarkInterval 288 312 :=
  (first_mark_intervals_join (first_mark_intervals_join (first_mark_intervals_join part288 part291) (first_mark_intervals_join part294 part297)) (first_mark_intervals_join (first_mark_intervals_join part300 part303) (first_mark_intervals_join part306 part309)))
#print axioms first_mark_288_312
end Erdos151.Order67.RankTwelveSupport
