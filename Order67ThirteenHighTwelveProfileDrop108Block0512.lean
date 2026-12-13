import Order67ThirteenHighTwelveProfileDropRecords

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private theorem section512 : DropInterval profile108 columns108 512 544 :=
  drop_interval_of_check _ _ 512 32 (by decide +kernel)
private theorem section544 : DropInterval profile108 columns108 544 576 :=
  drop_interval_of_check _ _ 544 32 (by decide +kernel)
private theorem section576 : DropInterval profile108 columns108 576 608 :=
  drop_interval_of_check _ _ 576 32 (by decide +kernel)
private theorem section608 : DropInterval profile108 columns108 608 640 :=
  drop_interval_of_check _ _ 608 32 (by decide +kernel)
private theorem section640 : DropInterval profile108 columns108 640 672 :=
  drop_interval_of_check _ _ 640 32 (by decide +kernel)
private theorem section672 : DropInterval profile108 columns108 672 704 :=
  drop_interval_of_check _ _ 672 32 (by decide +kernel)
private theorem section704 : DropInterval profile108 columns108 704 736 :=
  drop_interval_of_check _ _ 704 32 (by decide +kernel)
private theorem section736 : DropInterval profile108 columns108 736 768 :=
  drop_interval_of_check _ _ 736 32 (by decide +kernel)
theorem drop_108_512 : DropInterval profile108 columns108 512 768 :=
  (drop_interval_join (drop_interval_join (drop_interval_join section512 section544) (drop_interval_join section576 section608)) (drop_interval_join (drop_interval_join section640 section672) (drop_interval_join section704 section736)))
#print axioms drop_108_512
end Erdos151.Order67.RankTwelveProfile
