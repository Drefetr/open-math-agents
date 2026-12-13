import Order67ThirteenHighTwelveProfileDropRecords

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private theorem section4352 : DropInterval profile108 columns108 4352 4384 :=
  drop_interval_of_check _ _ 4352 32 (by decide +kernel)
private theorem section4384 : DropInterval profile108 columns108 4384 4416 :=
  drop_interval_of_check _ _ 4384 32 (by decide +kernel)
private theorem section4416 : DropInterval profile108 columns108 4416 4448 :=
  drop_interval_of_check _ _ 4416 32 (by decide +kernel)
private theorem section4448 : DropInterval profile108 columns108 4448 4480 :=
  drop_interval_of_check _ _ 4448 32 (by decide +kernel)
private theorem section4480 : DropInterval profile108 columns108 4480 4512 :=
  drop_interval_of_check _ _ 4480 32 (by decide +kernel)
private theorem section4512 : DropInterval profile108 columns108 4512 4544 :=
  drop_interval_of_check _ _ 4512 32 (by decide +kernel)
private theorem section4544 : DropInterval profile108 columns108 4544 4576 :=
  drop_interval_of_check _ _ 4544 32 (by decide +kernel)
private theorem section4576 : DropInterval profile108 columns108 4576 4608 :=
  drop_interval_of_check _ _ 4576 32 (by decide +kernel)
theorem drop_108_4352 : DropInterval profile108 columns108 4352 4608 :=
  (drop_interval_join (drop_interval_join (drop_interval_join section4352 section4384) (drop_interval_join section4416 section4448)) (drop_interval_join (drop_interval_join section4480 section4512) (drop_interval_join section4544 section4576)))
#print axioms drop_108_4352
end Erdos151.Order67.RankTwelveProfile
