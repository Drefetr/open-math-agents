import Order67ThirteenHighTwelveProfileDropRecords

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private theorem section5632 : DropInterval profile108 columns108 5632 5664 :=
  drop_interval_of_check _ _ 5632 32 (by decide +kernel)
private theorem section5664 : DropInterval profile108 columns108 5664 5696 :=
  drop_interval_of_check _ _ 5664 32 (by decide +kernel)
private theorem section5696 : DropInterval profile108 columns108 5696 5728 :=
  drop_interval_of_check _ _ 5696 32 (by decide +kernel)
private theorem section5728 : DropInterval profile108 columns108 5728 5760 :=
  drop_interval_of_check _ _ 5728 32 (by decide +kernel)
private theorem section5760 : DropInterval profile108 columns108 5760 5792 :=
  drop_interval_of_check _ _ 5760 32 (by decide +kernel)
private theorem section5792 : DropInterval profile108 columns108 5792 5824 :=
  drop_interval_of_check _ _ 5792 32 (by decide +kernel)
private theorem section5824 : DropInterval profile108 columns108 5824 5856 :=
  drop_interval_of_check _ _ 5824 32 (by decide +kernel)
private theorem section5856 : DropInterval profile108 columns108 5856 5888 :=
  drop_interval_of_check _ _ 5856 32 (by decide +kernel)
theorem drop_108_5632 : DropInterval profile108 columns108 5632 5888 :=
  (drop_interval_join (drop_interval_join (drop_interval_join section5632 section5664) (drop_interval_join section5696 section5728)) (drop_interval_join (drop_interval_join section5760 section5792) (drop_interval_join section5824 section5856)))
#print axioms drop_108_5632
end Erdos151.Order67.RankTwelveProfile
