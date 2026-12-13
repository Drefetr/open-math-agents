import Order67ThirteenHighTwelveProfileDropRecords

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private theorem section6400 : DropInterval profile108 columns108 6400 6432 :=
  drop_interval_of_check _ _ 6400 32 (by decide +kernel)
private theorem section6432 : DropInterval profile108 columns108 6432 6464 :=
  drop_interval_of_check _ _ 6432 32 (by decide +kernel)
private theorem section6464 : DropInterval profile108 columns108 6464 6496 :=
  drop_interval_of_check _ _ 6464 32 (by decide +kernel)
private theorem section6496 : DropInterval profile108 columns108 6496 6528 :=
  drop_interval_of_check _ _ 6496 32 (by decide +kernel)
private theorem section6528 : DropInterval profile108 columns108 6528 6560 :=
  drop_interval_of_check _ _ 6528 32 (by decide +kernel)
private theorem section6560 : DropInterval profile108 columns108 6560 6592 :=
  drop_interval_of_check _ _ 6560 32 (by decide +kernel)
private theorem section6592 : DropInterval profile108 columns108 6592 6624 :=
  drop_interval_of_check _ _ 6592 32 (by decide +kernel)
private theorem section6624 : DropInterval profile108 columns108 6624 6656 :=
  drop_interval_of_check _ _ 6624 32 (by decide +kernel)
theorem drop_108_6400 : DropInterval profile108 columns108 6400 6656 :=
  (drop_interval_join (drop_interval_join (drop_interval_join section6400 section6432) (drop_interval_join section6464 section6496)) (drop_interval_join (drop_interval_join section6528 section6560) (drop_interval_join section6592 section6624)))
#print axioms drop_108_6400
end Erdos151.Order67.RankTwelveProfile
