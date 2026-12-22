import Order67ThirteenHighTwelveFourIsolateChecks

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000
private theorem part72 : FirstMarkInterval 72 75 :=
  first_mark_interval_of_picks 72 3 #[10, 10, 10] (by decide +kernel)
private theorem part75 : FirstMarkInterval 75 78 :=
  first_mark_interval_of_picks 75 3 #[10, 10, 10] (by decide +kernel)
private theorem part78 : FirstMarkInterval 78 81 :=
  first_mark_interval_of_picks 78 3 #[10, 10, 10] (by decide +kernel)
private theorem part81 : FirstMarkInterval 81 84 :=
  first_mark_interval_of_picks 81 3 #[10, 10, 10] (by decide +kernel)
private theorem part84 : FirstMarkInterval 84 87 :=
  first_mark_interval_of_picks 84 3 #[10, 10, 10] (by decide +kernel)
private theorem part87 : FirstMarkInterval 87 90 :=
  first_mark_interval_of_picks 87 3 #[10, 10, 10] (by decide +kernel)
private theorem part90 : FirstMarkInterval 90 93 :=
  first_mark_interval_of_picks 90 3 #[10, 10, 10] (by decide +kernel)
private theorem part93 : FirstMarkInterval 93 96 :=
  first_mark_interval_of_picks 93 3 #[10, 10, 10] (by decide +kernel)
theorem first_mark_72_96 : FirstMarkInterval 72 96 :=
  (first_mark_intervals_join (first_mark_intervals_join (first_mark_intervals_join part72 part75) (first_mark_intervals_join part78 part81)) (first_mark_intervals_join (first_mark_intervals_join part84 part87) (first_mark_intervals_join part90 part93)))
#print axioms first_mark_72_96
end Erdos151.Order67.RankTwelveSupport
