import Order67ThirteenHighTwelveFourIsolateChecks

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000
private theorem part96 : FirstMarkInterval 96 99 :=
  first_mark_interval_of_picks 96 3 #[10, 10, 10] (by decide +kernel)
private theorem part99 : FirstMarkInterval 99 102 :=
  first_mark_interval_of_picks 99 3 #[10, 10, 10] (by decide +kernel)
private theorem part102 : FirstMarkInterval 102 105 :=
  first_mark_interval_of_picks 102 3 #[10, 10, 10] (by decide +kernel)
private theorem part105 : FirstMarkInterval 105 108 :=
  first_mark_interval_of_picks 105 3 #[10, 10, 10] (by decide +kernel)
private theorem part108 : FirstMarkInterval 108 111 :=
  first_mark_interval_of_picks 108 3 #[10, 10, 10] (by decide +kernel)
private theorem part111 : FirstMarkInterval 111 114 :=
  first_mark_interval_of_picks 111 3 #[10, 10, 10] (by decide +kernel)
private theorem part114 : FirstMarkInterval 114 117 :=
  first_mark_interval_of_picks 114 3 #[10, 10, 10] (by decide +kernel)
private theorem part117 : FirstMarkInterval 117 120 :=
  first_mark_interval_of_picks 117 3 #[10, 10, 10] (by decide +kernel)
theorem first_mark_96_120 : FirstMarkInterval 96 120 :=
  (first_mark_intervals_join (first_mark_intervals_join (first_mark_intervals_join part96 part99) (first_mark_intervals_join part102 part105)) (first_mark_intervals_join (first_mark_intervals_join part108 part111) (first_mark_intervals_join part114 part117)))
#print axioms first_mark_96_120
end Erdos151.Order67.RankTwelveSupport
