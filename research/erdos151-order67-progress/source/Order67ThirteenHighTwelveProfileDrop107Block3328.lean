import Order67ThirteenHighTwelveProfileDropRecords

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private theorem section3328 : DropInterval profile107 columns107 3328 3360 :=
  drop_interval_of_check _ _ 3328 32 (by decide +kernel)
private theorem section3360 : DropInterval profile107 columns107 3360 3392 :=
  drop_interval_of_check _ _ 3360 32 (by decide +kernel)
private theorem section3392 : DropInterval profile107 columns107 3392 3424 :=
  drop_interval_of_check _ _ 3392 32 (by decide +kernel)
private theorem section3424 : DropInterval profile107 columns107 3424 3456 :=
  drop_interval_of_check _ _ 3424 32 (by decide +kernel)
private theorem section3456 : DropInterval profile107 columns107 3456 3488 :=
  drop_interval_of_check _ _ 3456 32 (by decide +kernel)
private theorem section3488 : DropInterval profile107 columns107 3488 3520 :=
  drop_interval_of_check _ _ 3488 32 (by decide +kernel)
private theorem section3520 : DropInterval profile107 columns107 3520 3552 :=
  drop_interval_of_check _ _ 3520 32 (by decide +kernel)
private theorem section3552 : DropInterval profile107 columns107 3552 3584 :=
  drop_interval_of_check _ _ 3552 32 (by decide +kernel)
theorem drop_107_3328 : DropInterval profile107 columns107 3328 3584 :=
  (drop_interval_join (drop_interval_join (drop_interval_join section3328 section3360) (drop_interval_join section3392 section3424)) (drop_interval_join (drop_interval_join section3456 section3488) (drop_interval_join section3520 section3552)))
#print axioms drop_107_3328
end Erdos151.Order67.RankTwelveProfile
