import Order67ThirteenHighTwelveProfileDropRecords

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private theorem section256 : DropInterval profile107 columns107 256 288 :=
  drop_interval_of_check _ _ 256 32 (by decide +kernel)
private theorem section288 : DropInterval profile107 columns107 288 320 :=
  drop_interval_of_check _ _ 288 32 (by decide +kernel)
private theorem section320 : DropInterval profile107 columns107 320 352 :=
  drop_interval_of_check _ _ 320 32 (by decide +kernel)
private theorem section352 : DropInterval profile107 columns107 352 384 :=
  drop_interval_of_check _ _ 352 32 (by decide +kernel)
private theorem section384 : DropInterval profile107 columns107 384 416 :=
  drop_interval_of_check _ _ 384 32 (by decide +kernel)
private theorem section416 : DropInterval profile107 columns107 416 448 :=
  drop_interval_of_check _ _ 416 32 (by decide +kernel)
private theorem section448 : DropInterval profile107 columns107 448 480 :=
  drop_interval_of_check _ _ 448 32 (by decide +kernel)
private theorem section480 : DropInterval profile107 columns107 480 512 :=
  drop_interval_of_check _ _ 480 32 (by decide +kernel)
theorem drop_107_256 : DropInterval profile107 columns107 256 512 :=
  (drop_interval_join (drop_interval_join (drop_interval_join section256 section288) (drop_interval_join section320 section352)) (drop_interval_join (drop_interval_join section384 section416) (drop_interval_join section448 section480)))
#print axioms drop_107_256
end Erdos151.Order67.RankTwelveProfile
