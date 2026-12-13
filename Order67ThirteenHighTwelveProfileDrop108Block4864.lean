import Order67ThirteenHighTwelveProfileDropRecords

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private theorem section4864 : DropInterval profile108 columns108 4864 4896 :=
  drop_interval_of_check _ _ 4864 32 (by decide +kernel)
private theorem section4896 : DropInterval profile108 columns108 4896 4928 :=
  drop_interval_of_check _ _ 4896 32 (by decide +kernel)
private theorem section4928 : DropInterval profile108 columns108 4928 4960 :=
  drop_interval_of_check _ _ 4928 32 (by decide +kernel)
private theorem section4960 : DropInterval profile108 columns108 4960 4992 :=
  drop_interval_of_check _ _ 4960 32 (by decide +kernel)
private theorem section4992 : DropInterval profile108 columns108 4992 5024 :=
  drop_interval_of_check _ _ 4992 32 (by decide +kernel)
private theorem section5024 : DropInterval profile108 columns108 5024 5056 :=
  drop_interval_of_check _ _ 5024 32 (by decide +kernel)
private theorem section5056 : DropInterval profile108 columns108 5056 5088 :=
  drop_interval_of_check _ _ 5056 32 (by decide +kernel)
private theorem section5088 : DropInterval profile108 columns108 5088 5120 :=
  drop_interval_of_check _ _ 5088 32 (by decide +kernel)
theorem drop_108_4864 : DropInterval profile108 columns108 4864 5120 :=
  (drop_interval_join (drop_interval_join (drop_interval_join section4864 section4896) (drop_interval_join section4928 section4960)) (drop_interval_join (drop_interval_join section4992 section5024) (drop_interval_join section5056 section5088)))
#print axioms drop_108_4864
end Erdos151.Order67.RankTwelveProfile
