import Order67ThirteenHighTwelveProfileDropRecords

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private theorem section1536 : DropInterval profile107 columns107 1536 1568 :=
  drop_interval_of_check _ _ 1536 32 (by decide +kernel)
private theorem section1568 : DropInterval profile107 columns107 1568 1600 :=
  drop_interval_of_check _ _ 1568 32 (by decide +kernel)
private theorem section1600 : DropInterval profile107 columns107 1600 1632 :=
  drop_interval_of_check _ _ 1600 32 (by decide +kernel)
private theorem section1632 : DropInterval profile107 columns107 1632 1664 :=
  drop_interval_of_check _ _ 1632 32 (by decide +kernel)
private theorem section1664 : DropInterval profile107 columns107 1664 1696 :=
  drop_interval_of_check _ _ 1664 32 (by decide +kernel)
private theorem section1696 : DropInterval profile107 columns107 1696 1728 :=
  drop_interval_of_check _ _ 1696 32 (by decide +kernel)
private theorem section1728 : DropInterval profile107 columns107 1728 1760 :=
  drop_interval_of_check _ _ 1728 32 (by decide +kernel)
private theorem section1760 : DropInterval profile107 columns107 1760 1792 :=
  drop_interval_of_check _ _ 1760 32 (by decide +kernel)
theorem drop_107_1536 : DropInterval profile107 columns107 1536 1792 :=
  (drop_interval_join (drop_interval_join (drop_interval_join section1536 section1568) (drop_interval_join section1600 section1632)) (drop_interval_join (drop_interval_join section1664 section1696) (drop_interval_join section1728 section1760)))
#print axioms drop_107_1536
end Erdos151.Order67.RankTwelveProfile
