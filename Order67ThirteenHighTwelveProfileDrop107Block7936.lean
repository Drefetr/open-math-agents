import Order67ThirteenHighTwelveProfileDropRecords

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private theorem section7936 : DropInterval profile107 columns107 7936 7968 :=
  drop_interval_of_check _ _ 7936 32 (by decide +kernel)
private theorem section7968 : DropInterval profile107 columns107 7968 8000 :=
  drop_interval_of_check _ _ 7968 32 (by decide +kernel)
private theorem section8000 : DropInterval profile107 columns107 8000 8032 :=
  drop_interval_of_check _ _ 8000 32 (by decide +kernel)
private theorem section8032 : DropInterval profile107 columns107 8032 8064 :=
  drop_interval_of_check _ _ 8032 32 (by decide +kernel)
private theorem section8064 : DropInterval profile107 columns107 8064 8096 :=
  drop_interval_of_check _ _ 8064 32 (by decide +kernel)
private theorem section8096 : DropInterval profile107 columns107 8096 8128 :=
  drop_interval_of_check _ _ 8096 32 (by decide +kernel)
private theorem section8128 : DropInterval profile107 columns107 8128 8160 :=
  drop_interval_of_check _ _ 8128 32 (by decide +kernel)
private theorem section8160 : DropInterval profile107 columns107 8160 8192 :=
  drop_interval_of_check _ _ 8160 32 (by decide +kernel)
theorem drop_107_7936 : DropInterval profile107 columns107 7936 8192 :=
  (drop_interval_join (drop_interval_join (drop_interval_join section7936 section7968) (drop_interval_join section8000 section8032)) (drop_interval_join (drop_interval_join section8064 section8096) (drop_interval_join section8128 section8160)))
#print axioms drop_107_7936
end Erdos151.Order67.RankTwelveProfile
