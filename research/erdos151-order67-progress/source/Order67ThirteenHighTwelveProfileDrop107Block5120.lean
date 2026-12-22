import Order67ThirteenHighTwelveProfileDropRecords

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private theorem section5120 : DropInterval profile107 columns107 5120 5152 :=
  drop_interval_of_check _ _ 5120 32 (by decide +kernel)
private theorem section5152 : DropInterval profile107 columns107 5152 5184 :=
  drop_interval_of_check _ _ 5152 32 (by decide +kernel)
private theorem section5184 : DropInterval profile107 columns107 5184 5216 :=
  drop_interval_of_check _ _ 5184 32 (by decide +kernel)
private theorem section5216 : DropInterval profile107 columns107 5216 5248 :=
  drop_interval_of_check _ _ 5216 32 (by decide +kernel)
private theorem section5248 : DropInterval profile107 columns107 5248 5280 :=
  drop_interval_of_check _ _ 5248 32 (by decide +kernel)
private theorem section5280 : DropInterval profile107 columns107 5280 5312 :=
  drop_interval_of_check _ _ 5280 32 (by decide +kernel)
private theorem section5312 : DropInterval profile107 columns107 5312 5344 :=
  drop_interval_of_check _ _ 5312 32 (by decide +kernel)
private theorem section5344 : DropInterval profile107 columns107 5344 5376 :=
  drop_interval_of_check _ _ 5344 32 (by decide +kernel)
theorem drop_107_5120 : DropInterval profile107 columns107 5120 5376 :=
  (drop_interval_join (drop_interval_join (drop_interval_join section5120 section5152) (drop_interval_join section5184 section5216)) (drop_interval_join (drop_interval_join section5248 section5280) (drop_interval_join section5312 section5344)))
#print axioms drop_107_5120
end Erdos151.Order67.RankTwelveProfile
