import Order67ThirteenHighTwelveFourIsolateChecks

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000
private theorem part216 : FirstMarkInterval 216 219 :=
  first_mark_interval_of_picks 216 3 #[10, 10, 10] (by decide +kernel)
private theorem part219 : FirstMarkInterval 219 222 :=
  first_mark_interval_of_picks 219 3 #[10, 10, 10] (by decide +kernel)
private theorem part222 : FirstMarkInterval 222 225 :=
  first_mark_interval_of_picks 222 3 #[10, 10, 10] (by decide +kernel)
private theorem part225 : FirstMarkInterval 225 228 :=
  first_mark_interval_of_picks 225 3 #[10, 10, 10] (by decide +kernel)
private theorem part228 : FirstMarkInterval 228 231 :=
  first_mark_interval_of_picks 228 3 #[10, 10, 10] (by decide +kernel)
private theorem part231 : FirstMarkInterval 231 234 :=
  first_mark_interval_of_picks 231 3 #[10, 10, 10] (by decide +kernel)
private theorem part234 : FirstMarkInterval 234 237 :=
  first_mark_interval_of_picks 234 3 #[10, 10, 10] (by decide +kernel)
private theorem part237 : FirstMarkInterval 237 240 :=
  first_mark_interval_of_picks 237 3 #[10, 10, 10] (by decide +kernel)
theorem first_mark_216_240 : FirstMarkInterval 216 240 :=
  (first_mark_intervals_join (first_mark_intervals_join (first_mark_intervals_join part216 part219) (first_mark_intervals_join part222 part225)) (first_mark_intervals_join (first_mark_intervals_join part228 part231) (first_mark_intervals_join part234 part237)))
#print axioms first_mark_216_240
end Erdos151.Order67.RankTwelveSupport
