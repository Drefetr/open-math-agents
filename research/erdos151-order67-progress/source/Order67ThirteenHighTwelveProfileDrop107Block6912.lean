import Order67ThirteenHighTwelveProfileDropRecords

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private theorem section6912 : DropInterval profile107 columns107 6912 6944 :=
  drop_interval_of_check _ _ 6912 32 (by decide +kernel)
private theorem section6944 : DropInterval profile107 columns107 6944 6976 :=
  drop_interval_of_check _ _ 6944 32 (by decide +kernel)
private theorem section6976 : DropInterval profile107 columns107 6976 7008 :=
  drop_interval_of_check _ _ 6976 32 (by decide +kernel)
private theorem section7008 : DropInterval profile107 columns107 7008 7040 :=
  drop_interval_of_check _ _ 7008 32 (by decide +kernel)
private theorem section7040 : DropInterval profile107 columns107 7040 7072 :=
  drop_interval_of_check _ _ 7040 32 (by decide +kernel)
private theorem section7072 : DropInterval profile107 columns107 7072 7104 :=
  drop_interval_of_check _ _ 7072 32 (by decide +kernel)
private theorem section7104 : DropInterval profile107 columns107 7104 7136 :=
  drop_interval_of_check _ _ 7104 32 (by decide +kernel)
private theorem section7136 : DropInterval profile107 columns107 7136 7168 :=
  drop_interval_of_check _ _ 7136 32 (by decide +kernel)
theorem drop_107_6912 : DropInterval profile107 columns107 6912 7168 :=
  (drop_interval_join (drop_interval_join (drop_interval_join section6912 section6944) (drop_interval_join section6976 section7008)) (drop_interval_join (drop_interval_join section7040 section7072) (drop_interval_join section7104 section7136)))
#print axioms drop_107_6912
end Erdos151.Order67.RankTwelveProfile
