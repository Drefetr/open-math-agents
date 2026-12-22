import Order67ThirteenHighTwelveProfileDropRecords

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private theorem section3840 : DropInterval profile107 columns107 3840 3872 :=
  drop_interval_of_check _ _ 3840 32 (by decide +kernel)
private theorem section3872 : DropInterval profile107 columns107 3872 3904 :=
  drop_interval_of_check _ _ 3872 32 (by decide +kernel)
private theorem section3904 : DropInterval profile107 columns107 3904 3936 :=
  drop_interval_of_check _ _ 3904 32 (by decide +kernel)
private theorem section3936 : DropInterval profile107 columns107 3936 3968 :=
  drop_interval_of_check _ _ 3936 32 (by decide +kernel)
private theorem section3968 : DropInterval profile107 columns107 3968 4000 :=
  drop_interval_of_check _ _ 3968 32 (by decide +kernel)
private theorem section4000 : DropInterval profile107 columns107 4000 4032 :=
  drop_interval_of_check _ _ 4000 32 (by decide +kernel)
private theorem section4032 : DropInterval profile107 columns107 4032 4064 :=
  drop_interval_of_check _ _ 4032 32 (by decide +kernel)
private theorem section4064 : DropInterval profile107 columns107 4064 4096 :=
  drop_interval_of_check _ _ 4064 32 (by decide +kernel)
theorem drop_107_3840 : DropInterval profile107 columns107 3840 4096 :=
  (drop_interval_join (drop_interval_join (drop_interval_join section3840 section3872) (drop_interval_join section3904 section3936)) (drop_interval_join (drop_interval_join section3968 section4000) (drop_interval_join section4032 section4064)))
#print axioms drop_107_3840
end Erdos151.Order67.RankTwelveProfile
