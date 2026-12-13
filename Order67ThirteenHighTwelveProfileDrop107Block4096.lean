import Order67ThirteenHighTwelveProfileDropRecords

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private theorem section4096 : DropInterval profile107 columns107 4096 4128 :=
  drop_interval_of_check _ _ 4096 32 (by decide +kernel)
private theorem section4128 : DropInterval profile107 columns107 4128 4160 :=
  drop_interval_of_check _ _ 4128 32 (by decide +kernel)
private theorem section4160 : DropInterval profile107 columns107 4160 4192 :=
  drop_interval_of_check _ _ 4160 32 (by decide +kernel)
private theorem section4192 : DropInterval profile107 columns107 4192 4224 :=
  drop_interval_of_check _ _ 4192 32 (by decide +kernel)
private theorem section4224 : DropInterval profile107 columns107 4224 4256 :=
  drop_interval_of_check _ _ 4224 32 (by decide +kernel)
private theorem section4256 : DropInterval profile107 columns107 4256 4288 :=
  drop_interval_of_check _ _ 4256 32 (by decide +kernel)
private theorem section4288 : DropInterval profile107 columns107 4288 4320 :=
  drop_interval_of_check _ _ 4288 32 (by decide +kernel)
private theorem section4320 : DropInterval profile107 columns107 4320 4352 :=
  drop_interval_of_check _ _ 4320 32 (by decide +kernel)
theorem drop_107_4096 : DropInterval profile107 columns107 4096 4352 :=
  (drop_interval_join (drop_interval_join (drop_interval_join section4096 section4128) (drop_interval_join section4160 section4192)) (drop_interval_join (drop_interval_join section4224 section4256) (drop_interval_join section4288 section4320)))
#print axioms drop_107_4096
end Erdos151.Order67.RankTwelveProfile
