import Order67ThirteenHighTwelveFourIsolateChecks

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000
private theorem part168 : FirstMarkInterval 168 171 :=
  first_mark_interval_of_picks 168 3 #[10, 10, 2610] (by decide +kernel)
private theorem part171 : FirstMarkInterval 171 174 :=
  first_mark_interval_of_picks 171 3 #[2610, 10, 10] (by decide +kernel)
private theorem part174 : FirstMarkInterval 174 177 :=
  first_mark_interval_of_picks 174 3 #[10, 10, 10] (by decide +kernel)
private theorem part177 : FirstMarkInterval 177 180 :=
  first_mark_interval_of_picks 177 3 #[10, 10, 163] (by decide +kernel)
private theorem part180 : FirstMarkInterval 180 183 :=
  first_mark_interval_of_picks 180 3 #[10, 10, 10] (by decide +kernel)
private theorem part183 : FirstMarkInterval 183 186 :=
  first_mark_interval_of_picks 183 3 #[10, 10, 10] (by decide +kernel)
private theorem part186 : FirstMarkInterval 186 189 :=
  first_mark_interval_of_picks 186 3 #[10, 10, 10] (by decide +kernel)
private theorem part189 : FirstMarkInterval 189 192 :=
  first_mark_interval_of_picks 189 3 #[10, 10, 10] (by decide +kernel)
theorem first_mark_168_192 : FirstMarkInterval 168 192 :=
  (first_mark_intervals_join (first_mark_intervals_join (first_mark_intervals_join part168 part171) (first_mark_intervals_join part174 part177)) (first_mark_intervals_join (first_mark_intervals_join part180 part183) (first_mark_intervals_join part186 part189)))
#print axioms first_mark_168_192
end Erdos151.Order67.RankTwelveSupport
