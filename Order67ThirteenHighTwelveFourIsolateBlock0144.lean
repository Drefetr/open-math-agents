import Order67ThirteenHighTwelveFourIsolateChecks

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000
private theorem part144 : FirstMarkInterval 144 147 :=
  first_mark_interval_of_picks 144 3 #[10, 10, 10] (by decide +kernel)
private theorem part147 : FirstMarkInterval 147 150 :=
  first_mark_interval_of_picks 147 3 #[10, 10, 10] (by decide +kernel)
private theorem part150 : FirstMarkInterval 150 153 :=
  first_mark_interval_of_picks 150 3 #[10, 10, 10] (by decide +kernel)
private theorem part153 : FirstMarkInterval 153 156 :=
  first_mark_interval_of_picks 153 3 #[10, 10, 10] (by decide +kernel)
private theorem part156 : FirstMarkInterval 156 159 :=
  first_mark_interval_of_picks 156 3 #[10, 10, 10] (by decide +kernel)
private theorem part159 : FirstMarkInterval 159 162 :=
  first_mark_interval_of_picks 159 3 #[10, 10, 10] (by decide +kernel)
private theorem part162 : FirstMarkInterval 162 165 :=
  first_mark_interval_of_picks 162 3 #[10, 10, 10] (by decide +kernel)
private theorem part165 : FirstMarkInterval 165 168 :=
  first_mark_interval_of_picks 165 3 #[10, 10, 10] (by decide +kernel)
theorem first_mark_144_168 : FirstMarkInterval 144 168 :=
  (first_mark_intervals_join (first_mark_intervals_join (first_mark_intervals_join part144 part147) (first_mark_intervals_join part150 part153)) (first_mark_intervals_join (first_mark_intervals_join part156 part159) (first_mark_intervals_join part162 part165)))
#print axioms first_mark_144_168
end Erdos151.Order67.RankTwelveSupport
