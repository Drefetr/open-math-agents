import Order67ThirteenHighTwelveProfileDropRecords

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private theorem section2304 : DropInterval profile108 columns108 2304 2336 :=
  drop_interval_of_check _ _ 2304 32 (by decide +kernel)
private theorem section2336 : DropInterval profile108 columns108 2336 2368 :=
  drop_interval_of_check _ _ 2336 32 (by decide +kernel)
private theorem section2368 : DropInterval profile108 columns108 2368 2400 :=
  drop_interval_of_check _ _ 2368 32 (by decide +kernel)
private theorem section2400 : DropInterval profile108 columns108 2400 2432 :=
  drop_interval_of_check _ _ 2400 32 (by decide +kernel)
private theorem section2432 : DropInterval profile108 columns108 2432 2464 :=
  drop_interval_of_check _ _ 2432 32 (by decide +kernel)
private theorem section2464 : DropInterval profile108 columns108 2464 2496 :=
  drop_interval_of_check _ _ 2464 32 (by decide +kernel)
private theorem section2496 : DropInterval profile108 columns108 2496 2528 :=
  drop_interval_of_check _ _ 2496 32 (by decide +kernel)
private theorem section2528 : DropInterval profile108 columns108 2528 2560 :=
  drop_interval_of_check _ _ 2528 32 (by decide +kernel)
theorem drop_108_2304 : DropInterval profile108 columns108 2304 2560 :=
  (drop_interval_join (drop_interval_join (drop_interval_join section2304 section2336) (drop_interval_join section2368 section2400)) (drop_interval_join (drop_interval_join section2432 section2464) (drop_interval_join section2496 section2528)))
#print axioms drop_108_2304
end Erdos151.Order67.RankTwelveProfile
