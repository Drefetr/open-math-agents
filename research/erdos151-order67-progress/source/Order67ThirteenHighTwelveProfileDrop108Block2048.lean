import Order67ThirteenHighTwelveProfileDropRecords

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private theorem section2048 : DropInterval profile108 columns108 2048 2080 :=
  drop_interval_of_check _ _ 2048 32 (by decide +kernel)
private theorem section2080 : DropInterval profile108 columns108 2080 2112 :=
  drop_interval_of_check _ _ 2080 32 (by decide +kernel)
private theorem section2112 : DropInterval profile108 columns108 2112 2144 :=
  drop_interval_of_check _ _ 2112 32 (by decide +kernel)
private theorem section2144 : DropInterval profile108 columns108 2144 2176 :=
  drop_interval_of_check _ _ 2144 32 (by decide +kernel)
private theorem section2176 : DropInterval profile108 columns108 2176 2208 :=
  drop_interval_of_check _ _ 2176 32 (by decide +kernel)
private theorem section2208 : DropInterval profile108 columns108 2208 2240 :=
  drop_interval_of_check _ _ 2208 32 (by decide +kernel)
private theorem section2240 : DropInterval profile108 columns108 2240 2272 :=
  drop_interval_of_check _ _ 2240 32 (by decide +kernel)
private theorem section2272 : DropInterval profile108 columns108 2272 2304 :=
  drop_interval_of_check _ _ 2272 32 (by decide +kernel)
theorem drop_108_2048 : DropInterval profile108 columns108 2048 2304 :=
  (drop_interval_join (drop_interval_join (drop_interval_join section2048 section2080) (drop_interval_join section2112 section2144)) (drop_interval_join (drop_interval_join section2176 section2208) (drop_interval_join section2240 section2272)))
#print axioms drop_108_2048
end Erdos151.Order67.RankTwelveProfile
