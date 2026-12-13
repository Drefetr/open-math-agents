import Order67ThirteenHighTwelveFourIsolateChecks

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000
private theorem part24 : FirstMarkInterval 24 27 :=
  first_mark_interval_of_picks 24 3 #[10, 10, 10] (by decide +kernel)
private theorem part27 : FirstMarkInterval 27 30 :=
  first_mark_interval_of_picks 27 3 #[10, 10, 10] (by decide +kernel)
private theorem part30 : FirstMarkInterval 30 33 :=
  first_mark_interval_of_picks 30 3 #[10, 10, 10] (by decide +kernel)
private theorem part33 : FirstMarkInterval 33 36 :=
  first_mark_interval_of_picks 33 3 #[10, 10, 10] (by decide +kernel)
private theorem part36 : FirstMarkInterval 36 39 :=
  first_mark_interval_of_picks 36 3 #[10, 10, 10] (by decide +kernel)
private theorem part39 : FirstMarkInterval 39 42 :=
  first_mark_interval_of_picks 39 3 #[10, 10, 10] (by decide +kernel)
private theorem part42 : FirstMarkInterval 42 45 :=
  first_mark_interval_of_picks 42 3 #[10, 10, 10] (by decide +kernel)
private theorem part45 : FirstMarkInterval 45 48 :=
  first_mark_interval_of_picks 45 3 #[10, 10, 10] (by decide +kernel)
theorem first_mark_24_48 : FirstMarkInterval 24 48 :=
  (first_mark_intervals_join (first_mark_intervals_join (first_mark_intervals_join part24 part27) (first_mark_intervals_join part30 part33)) (first_mark_intervals_join (first_mark_intervals_join part36 part39) (first_mark_intervals_join part42 part45)))
#print axioms first_mark_24_48
end Erdos151.Order67.RankTwelveSupport
