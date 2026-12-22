import Order67ThirteenHighTwelveProfileDropRecords

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private theorem section1024 : DropInterval profile107 columns107 1024 1056 :=
  drop_interval_of_check _ _ 1024 32 (by decide +kernel)
private theorem section1056 : DropInterval profile107 columns107 1056 1088 :=
  drop_interval_of_check _ _ 1056 32 (by decide +kernel)
private theorem section1088 : DropInterval profile107 columns107 1088 1120 :=
  drop_interval_of_check _ _ 1088 32 (by decide +kernel)
private theorem section1120 : DropInterval profile107 columns107 1120 1152 :=
  drop_interval_of_check _ _ 1120 32 (by decide +kernel)
private theorem section1152 : DropInterval profile107 columns107 1152 1184 :=
  drop_interval_of_check _ _ 1152 32 (by decide +kernel)
private theorem section1184 : DropInterval profile107 columns107 1184 1216 :=
  drop_interval_of_check _ _ 1184 32 (by decide +kernel)
private theorem section1216 : DropInterval profile107 columns107 1216 1248 :=
  drop_interval_of_check _ _ 1216 32 (by decide +kernel)
private theorem section1248 : DropInterval profile107 columns107 1248 1280 :=
  drop_interval_of_check _ _ 1248 32 (by decide +kernel)
theorem drop_107_1024 : DropInterval profile107 columns107 1024 1280 :=
  (drop_interval_join (drop_interval_join (drop_interval_join section1024 section1056) (drop_interval_join section1088 section1120)) (drop_interval_join (drop_interval_join section1152 section1184) (drop_interval_join section1216 section1248)))
#print axioms drop_107_1024
end Erdos151.Order67.RankTwelveProfile
