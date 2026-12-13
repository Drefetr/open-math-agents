import Order67ThirteenHighTwelveProfileDropRecords

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private theorem section6144 : DropInterval profile108 columns108 6144 6176 :=
  drop_interval_of_check _ _ 6144 32 (by decide +kernel)
private theorem section6176 : DropInterval profile108 columns108 6176 6208 :=
  drop_interval_of_check _ _ 6176 32 (by decide +kernel)
private theorem section6208 : DropInterval profile108 columns108 6208 6240 :=
  drop_interval_of_check _ _ 6208 32 (by decide +kernel)
private theorem section6240 : DropInterval profile108 columns108 6240 6272 :=
  drop_interval_of_check _ _ 6240 32 (by decide +kernel)
private theorem section6272 : DropInterval profile108 columns108 6272 6304 :=
  drop_interval_of_check _ _ 6272 32 (by decide +kernel)
private theorem section6304 : DropInterval profile108 columns108 6304 6336 :=
  drop_interval_of_check _ _ 6304 32 (by decide +kernel)
private theorem section6336 : DropInterval profile108 columns108 6336 6368 :=
  drop_interval_of_check _ _ 6336 32 (by decide +kernel)
private theorem section6368 : DropInterval profile108 columns108 6368 6400 :=
  drop_interval_of_check _ _ 6368 32 (by decide +kernel)
theorem drop_108_6144 : DropInterval profile108 columns108 6144 6400 :=
  (drop_interval_join (drop_interval_join (drop_interval_join section6144 section6176) (drop_interval_join section6208 section6240)) (drop_interval_join (drop_interval_join section6272 section6304) (drop_interval_join section6336 section6368)))
#print axioms drop_108_6144
end Erdos151.Order67.RankTwelveProfile
