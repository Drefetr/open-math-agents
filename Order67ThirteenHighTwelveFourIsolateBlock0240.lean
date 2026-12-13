import Order67ThirteenHighTwelveFourIsolateChecks

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000
private theorem part240 : FirstMarkInterval 240 243 :=
  first_mark_interval_of_picks 240 3 #[10, 10, 10] (by decide +kernel)
private theorem part243 : FirstMarkInterval 243 246 :=
  first_mark_interval_of_picks 243 3 #[10, 10, 10] (by decide +kernel)
private theorem part246 : FirstMarkInterval 246 249 :=
  first_mark_interval_of_picks 246 3 #[10, 10, 10] (by decide +kernel)
private theorem part249 : FirstMarkInterval 249 252 :=
  first_mark_interval_of_picks 249 3 #[10, 10, 10] (by decide +kernel)
private theorem part252 : FirstMarkInterval 252 255 :=
  first_mark_interval_of_picks 252 3 #[10, 10, 10] (by decide +kernel)
private theorem part255 : FirstMarkInterval 255 258 :=
  first_mark_interval_of_picks 255 3 #[10, 10, 10] (by decide +kernel)
private theorem part258 : FirstMarkInterval 258 261 :=
  first_mark_interval_of_picks 258 3 #[10, 10, 10] (by decide +kernel)
private theorem part261 : FirstMarkInterval 261 264 :=
  first_mark_interval_of_picks 261 3 #[10, 10, 10] (by decide +kernel)
theorem first_mark_240_264 : FirstMarkInterval 240 264 :=
  (first_mark_intervals_join (first_mark_intervals_join (first_mark_intervals_join part240 part243) (first_mark_intervals_join part246 part249)) (first_mark_intervals_join (first_mark_intervals_join part252 part255) (first_mark_intervals_join part258 part261)))
#print axioms first_mark_240_264
end Erdos151.Order67.RankTwelveSupport
