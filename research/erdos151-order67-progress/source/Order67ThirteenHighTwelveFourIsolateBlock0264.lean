import Order67ThirteenHighTwelveFourIsolateChecks

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000
private theorem part264 : FirstMarkInterval 264 267 :=
  first_mark_interval_of_picks 264 3 #[10, 10, 10] (by decide +kernel)
private theorem part267 : FirstMarkInterval 267 270 :=
  first_mark_interval_of_picks 267 3 #[10, 10, 10] (by decide +kernel)
private theorem part270 : FirstMarkInterval 270 273 :=
  first_mark_interval_of_picks 270 3 #[10, 10, 10] (by decide +kernel)
private theorem part273 : FirstMarkInterval 273 276 :=
  first_mark_interval_of_picks 273 3 #[10, 10, 10] (by decide +kernel)
private theorem part276 : FirstMarkInterval 276 279 :=
  first_mark_interval_of_picks 276 3 #[10, 10, 10] (by decide +kernel)
private theorem part279 : FirstMarkInterval 279 282 :=
  first_mark_interval_of_picks 279 3 #[10, 10, 10] (by decide +kernel)
private theorem part282 : FirstMarkInterval 282 285 :=
  first_mark_interval_of_picks 282 3 #[10, 10, 10] (by decide +kernel)
private theorem part285 : FirstMarkInterval 285 288 :=
  first_mark_interval_of_picks 285 3 #[10, 10, 10] (by decide +kernel)
theorem first_mark_264_288 : FirstMarkInterval 264 288 :=
  (first_mark_intervals_join (first_mark_intervals_join (first_mark_intervals_join part264 part267) (first_mark_intervals_join part270 part273)) (first_mark_intervals_join (first_mark_intervals_join part276 part279) (first_mark_intervals_join part282 part285)))
#print axioms first_mark_264_288
end Erdos151.Order67.RankTwelveSupport
