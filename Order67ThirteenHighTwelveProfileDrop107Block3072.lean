import Order67ThirteenHighTwelveProfileDropRecords

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private theorem section3072 : DropInterval profile107 columns107 3072 3104 :=
  drop_interval_of_check _ _ 3072 32 (by decide +kernel)
private theorem section3104 : DropInterval profile107 columns107 3104 3136 :=
  drop_interval_of_check _ _ 3104 32 (by decide +kernel)
private theorem section3136 : DropInterval profile107 columns107 3136 3168 :=
  drop_interval_of_check _ _ 3136 32 (by decide +kernel)
private theorem section3168 : DropInterval profile107 columns107 3168 3200 :=
  drop_interval_of_check _ _ 3168 32 (by decide +kernel)
private theorem section3200 : DropInterval profile107 columns107 3200 3232 :=
  drop_interval_of_check _ _ 3200 32 (by decide +kernel)
private theorem section3232 : DropInterval profile107 columns107 3232 3264 :=
  drop_interval_of_check _ _ 3232 32 (by decide +kernel)
private theorem section3264 : DropInterval profile107 columns107 3264 3296 :=
  drop_interval_of_check _ _ 3264 32 (by decide +kernel)
private theorem section3296 : DropInterval profile107 columns107 3296 3328 :=
  drop_interval_of_check _ _ 3296 32 (by decide +kernel)
theorem drop_107_3072 : DropInterval profile107 columns107 3072 3328 :=
  (drop_interval_join (drop_interval_join (drop_interval_join section3072 section3104) (drop_interval_join section3136 section3168)) (drop_interval_join (drop_interval_join section3200 section3232) (drop_interval_join section3264 section3296)))
#print axioms drop_107_3072
end Erdos151.Order67.RankTwelveProfile
