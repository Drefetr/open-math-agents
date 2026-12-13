import Order67ThirteenHighTwelveProfileDropRecords

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private theorem section1792 : DropInterval profile108 columns108 1792 1824 :=
  drop_interval_of_check _ _ 1792 32 (by decide +kernel)
private theorem section1824 : DropInterval profile108 columns108 1824 1856 :=
  drop_interval_of_check _ _ 1824 32 (by decide +kernel)
private theorem section1856 : DropInterval profile108 columns108 1856 1888 :=
  drop_interval_of_check _ _ 1856 32 (by decide +kernel)
private theorem section1888 : DropInterval profile108 columns108 1888 1920 :=
  drop_interval_of_check _ _ 1888 32 (by decide +kernel)
private theorem section1920 : DropInterval profile108 columns108 1920 1952 :=
  drop_interval_of_check _ _ 1920 32 (by decide +kernel)
private theorem section1952 : DropInterval profile108 columns108 1952 1984 :=
  drop_interval_of_check _ _ 1952 32 (by decide +kernel)
private theorem section1984 : DropInterval profile108 columns108 1984 2016 :=
  drop_interval_of_check _ _ 1984 32 (by decide +kernel)
private theorem section2016 : DropInterval profile108 columns108 2016 2048 :=
  drop_interval_of_check _ _ 2016 32 (by decide +kernel)
theorem drop_108_1792 : DropInterval profile108 columns108 1792 2048 :=
  (drop_interval_join (drop_interval_join (drop_interval_join section1792 section1824) (drop_interval_join section1856 section1888)) (drop_interval_join (drop_interval_join section1920 section1952) (drop_interval_join section1984 section2016)))
#print axioms drop_108_1792
end Erdos151.Order67.RankTwelveProfile
