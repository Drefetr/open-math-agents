import Order67ThirteenHighTwelveFourIsolateChecks

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000
private theorem part120 : FirstMarkInterval 120 123 :=
  first_mark_interval_of_picks 120 3 #[10, 10, 10] (by decide +kernel)
private theorem part123 : FirstMarkInterval 123 126 :=
  first_mark_interval_of_picks 123 3 #[10, 10, 10] (by decide +kernel)
private theorem part126 : FirstMarkInterval 126 129 :=
  first_mark_interval_of_picks 126 3 #[10, 10, 10] (by decide +kernel)
private theorem part129 : FirstMarkInterval 129 132 :=
  first_mark_interval_of_picks 129 3 #[10, 10, 10] (by decide +kernel)
private theorem part132 : FirstMarkInterval 132 135 :=
  first_mark_interval_of_picks 132 3 #[10, 10, 10] (by decide +kernel)
private theorem part135 : FirstMarkInterval 135 138 :=
  first_mark_interval_of_picks 135 3 #[10, 10, 10] (by decide +kernel)
private theorem part138 : FirstMarkInterval 138 141 :=
  first_mark_interval_of_picks 138 3 #[10, 10, 10] (by decide +kernel)
private theorem part141 : FirstMarkInterval 141 144 :=
  first_mark_interval_of_picks 141 3 #[10, 10, 10] (by decide +kernel)
theorem first_mark_120_144 : FirstMarkInterval 120 144 :=
  (first_mark_intervals_join (first_mark_intervals_join (first_mark_intervals_join part120 part123) (first_mark_intervals_join part126 part129)) (first_mark_intervals_join (first_mark_intervals_join part132 part135) (first_mark_intervals_join part138 part141)))
#print axioms first_mark_120_144
end Erdos151.Order67.RankTwelveSupport
