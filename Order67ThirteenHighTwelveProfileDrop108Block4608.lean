import Order67ThirteenHighTwelveProfileDropRecords

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private theorem section4608 : DropInterval profile108 columns108 4608 4640 :=
  drop_interval_of_check _ _ 4608 32 (by decide +kernel)
private theorem section4640 : DropInterval profile108 columns108 4640 4672 :=
  drop_interval_of_check _ _ 4640 32 (by decide +kernel)
private theorem section4672 : DropInterval profile108 columns108 4672 4704 :=
  drop_interval_of_check _ _ 4672 32 (by decide +kernel)
private theorem section4704 : DropInterval profile108 columns108 4704 4736 :=
  drop_interval_of_check _ _ 4704 32 (by decide +kernel)
private theorem section4736 : DropInterval profile108 columns108 4736 4768 :=
  drop_interval_of_check _ _ 4736 32 (by decide +kernel)
private theorem section4768 : DropInterval profile108 columns108 4768 4800 :=
  drop_interval_of_check _ _ 4768 32 (by decide +kernel)
private theorem section4800 : DropInterval profile108 columns108 4800 4832 :=
  drop_interval_of_check _ _ 4800 32 (by decide +kernel)
private theorem section4832 : DropInterval profile108 columns108 4832 4864 :=
  drop_interval_of_check _ _ 4832 32 (by decide +kernel)
theorem drop_108_4608 : DropInterval profile108 columns108 4608 4864 :=
  (drop_interval_join (drop_interval_join (drop_interval_join section4608 section4640) (drop_interval_join section4672 section4704)) (drop_interval_join (drop_interval_join section4736 section4768) (drop_interval_join section4800 section4832)))
#print axioms drop_108_4608
end Erdos151.Order67.RankTwelveProfile
