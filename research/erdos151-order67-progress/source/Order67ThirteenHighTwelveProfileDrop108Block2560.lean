import Order67ThirteenHighTwelveProfileDropRecords

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private theorem section2560 : DropInterval profile108 columns108 2560 2592 :=
  drop_interval_of_check _ _ 2560 32 (by decide +kernel)
private theorem section2592 : DropInterval profile108 columns108 2592 2624 :=
  drop_interval_of_check _ _ 2592 32 (by decide +kernel)
private theorem section2624 : DropInterval profile108 columns108 2624 2656 :=
  drop_interval_of_check _ _ 2624 32 (by decide +kernel)
private theorem section2656 : DropInterval profile108 columns108 2656 2688 :=
  drop_interval_of_check _ _ 2656 32 (by decide +kernel)
private theorem section2688 : DropInterval profile108 columns108 2688 2720 :=
  drop_interval_of_check _ _ 2688 32 (by decide +kernel)
private theorem section2720 : DropInterval profile108 columns108 2720 2752 :=
  drop_interval_of_check _ _ 2720 32 (by decide +kernel)
private theorem section2752 : DropInterval profile108 columns108 2752 2784 :=
  drop_interval_of_check _ _ 2752 32 (by decide +kernel)
private theorem section2784 : DropInterval profile108 columns108 2784 2816 :=
  drop_interval_of_check _ _ 2784 32 (by decide +kernel)
theorem drop_108_2560 : DropInterval profile108 columns108 2560 2816 :=
  (drop_interval_join (drop_interval_join (drop_interval_join section2560 section2592) (drop_interval_join section2624 section2656)) (drop_interval_join (drop_interval_join section2688 section2720) (drop_interval_join section2752 section2784)))
#print axioms drop_108_2560
end Erdos151.Order67.RankTwelveProfile
