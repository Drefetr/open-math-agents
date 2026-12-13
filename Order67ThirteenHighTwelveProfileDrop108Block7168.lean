import Order67ThirteenHighTwelveProfileDropRecords

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private theorem section7168 : DropInterval profile108 columns108 7168 7200 :=
  drop_interval_of_check _ _ 7168 32 (by decide +kernel)
private theorem section7200 : DropInterval profile108 columns108 7200 7232 :=
  drop_interval_of_check _ _ 7200 32 (by decide +kernel)
private theorem section7232 : DropInterval profile108 columns108 7232 7264 :=
  drop_interval_of_check _ _ 7232 32 (by decide +kernel)
private theorem section7264 : DropInterval profile108 columns108 7264 7296 :=
  drop_interval_of_check _ _ 7264 32 (by decide +kernel)
private theorem section7296 : DropInterval profile108 columns108 7296 7328 :=
  drop_interval_of_check _ _ 7296 32 (by decide +kernel)
private theorem section7328 : DropInterval profile108 columns108 7328 7360 :=
  drop_interval_of_check _ _ 7328 32 (by decide +kernel)
private theorem section7360 : DropInterval profile108 columns108 7360 7392 :=
  drop_interval_of_check _ _ 7360 32 (by decide +kernel)
private theorem section7392 : DropInterval profile108 columns108 7392 7424 :=
  drop_interval_of_check _ _ 7392 32 (by decide +kernel)
theorem drop_108_7168 : DropInterval profile108 columns108 7168 7424 :=
  (drop_interval_join (drop_interval_join (drop_interval_join section7168 section7200) (drop_interval_join section7232 section7264)) (drop_interval_join (drop_interval_join section7296 section7328) (drop_interval_join section7360 section7392)))
#print axioms drop_108_7168
end Erdos151.Order67.RankTwelveProfile
