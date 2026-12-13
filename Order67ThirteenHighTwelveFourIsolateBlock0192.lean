import Order67ThirteenHighTwelveFourIsolateChecks

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000
private theorem part192 : FirstMarkInterval 192 195 :=
  first_mark_interval_of_picks 192 3 #[10, 10, 10] (by decide +kernel)
private theorem part195 : FirstMarkInterval 195 198 :=
  first_mark_interval_of_picks 195 3 #[10, 10, 10] (by decide +kernel)
private theorem part198 : FirstMarkInterval 198 201 :=
  first_mark_interval_of_picks 198 3 #[10, 10, 10] (by decide +kernel)
private theorem part201 : FirstMarkInterval 201 204 :=
  first_mark_interval_of_picks 201 3 #[10, 10, 10] (by decide +kernel)
private theorem part204 : FirstMarkInterval 204 207 :=
  first_mark_interval_of_picks 204 3 #[10, 10, 10] (by decide +kernel)
private theorem part207 : FirstMarkInterval 207 210 :=
  first_mark_interval_of_picks 207 3 #[10, 164, 164] (by decide +kernel)
private theorem part210 : FirstMarkInterval 210 213 :=
  first_mark_interval_of_picks 210 3 #[10, 10, 10] (by decide +kernel)
private theorem part213 : FirstMarkInterval 213 216 :=
  first_mark_interval_of_picks 213 3 #[10, 10, 10] (by decide +kernel)
theorem first_mark_192_216 : FirstMarkInterval 192 216 :=
  (first_mark_intervals_join (first_mark_intervals_join (first_mark_intervals_join part192 part195) (first_mark_intervals_join part198 part201)) (first_mark_intervals_join (first_mark_intervals_join part204 part207) (first_mark_intervals_join part210 part213)))
#print axioms first_mark_192_216
end Erdos151.Order67.RankTwelveSupport
