import Order67ThirteenHighTwelveFourIsolateChecks

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000
private theorem part48 : FirstMarkInterval 48 51 :=
  first_mark_interval_of_picks 48 3 #[10, 10, 10] (by decide +kernel)
private theorem part51 : FirstMarkInterval 51 54 :=
  first_mark_interval_of_picks 51 3 #[10, 10, 10] (by decide +kernel)
private theorem part54 : FirstMarkInterval 54 57 :=
  first_mark_interval_of_picks 54 3 #[10, 10, 10] (by decide +kernel)
private theorem part57 : FirstMarkInterval 57 60 :=
  first_mark_interval_of_picks 57 3 #[10, 10, 10] (by decide +kernel)
private theorem part60 : FirstMarkInterval 60 63 :=
  first_mark_interval_of_picks 60 3 #[10, 10, 10] (by decide +kernel)
private theorem part63 : FirstMarkInterval 63 66 :=
  first_mark_interval_of_picks 63 3 #[10, 10, 10] (by decide +kernel)
private theorem part66 : FirstMarkInterval 66 69 :=
  first_mark_interval_of_picks 66 3 #[10, 10, 10] (by decide +kernel)
private theorem part69 : FirstMarkInterval 69 72 :=
  first_mark_interval_of_picks 69 3 #[10, 10, 10] (by decide +kernel)
theorem first_mark_48_72 : FirstMarkInterval 48 72 :=
  (first_mark_intervals_join (first_mark_intervals_join (first_mark_intervals_join part48 part51) (first_mark_intervals_join part54 part57)) (first_mark_intervals_join (first_mark_intervals_join part60 part63) (first_mark_intervals_join part66 part69)))
#print axioms first_mark_48_72
end Erdos151.Order67.RankTwelveSupport
