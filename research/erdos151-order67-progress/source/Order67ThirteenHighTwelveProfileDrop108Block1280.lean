import Order67ThirteenHighTwelveProfileDropRecords

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private theorem section1280 : DropInterval profile108 columns108 1280 1312 :=
  drop_interval_of_check _ _ 1280 32 (by decide +kernel)
private theorem section1312 : DropInterval profile108 columns108 1312 1344 :=
  drop_interval_of_check _ _ 1312 32 (by decide +kernel)
private theorem section1344 : DropInterval profile108 columns108 1344 1376 :=
  drop_interval_of_check _ _ 1344 32 (by decide +kernel)
private theorem section1376 : DropInterval profile108 columns108 1376 1408 :=
  drop_interval_of_check _ _ 1376 32 (by decide +kernel)
private theorem section1408 : DropInterval profile108 columns108 1408 1440 :=
  drop_interval_of_check _ _ 1408 32 (by decide +kernel)
private theorem section1440 : DropInterval profile108 columns108 1440 1472 :=
  drop_interval_of_check _ _ 1440 32 (by decide +kernel)
private theorem section1472 : DropInterval profile108 columns108 1472 1504 :=
  drop_interval_of_check _ _ 1472 32 (by decide +kernel)
private theorem section1504 : DropInterval profile108 columns108 1504 1536 :=
  drop_interval_of_check _ _ 1504 32 (by decide +kernel)
theorem drop_108_1280 : DropInterval profile108 columns108 1280 1536 :=
  (drop_interval_join (drop_interval_join (drop_interval_join section1280 section1312) (drop_interval_join section1344 section1376)) (drop_interval_join (drop_interval_join section1408 section1440) (drop_interval_join section1472 section1504)))
#print axioms drop_108_1280
end Erdos151.Order67.RankTwelveProfile
