import Order67ThirteenHighTwelveProfileDropRecords

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private theorem section6656 : DropInterval profile108 columns108 6656 6688 :=
  drop_interval_of_check _ _ 6656 32 (by decide +kernel)
private theorem section6688 : DropInterval profile108 columns108 6688 6720 :=
  drop_interval_of_check _ _ 6688 32 (by decide +kernel)
private theorem section6720 : DropInterval profile108 columns108 6720 6752 :=
  drop_interval_of_check _ _ 6720 32 (by decide +kernel)
private theorem section6752 : DropInterval profile108 columns108 6752 6784 :=
  drop_interval_of_check _ _ 6752 32 (by decide +kernel)
private theorem section6784 : DropInterval profile108 columns108 6784 6816 :=
  drop_interval_of_check _ _ 6784 32 (by decide +kernel)
private theorem section6816 : DropInterval profile108 columns108 6816 6848 :=
  drop_interval_of_check _ _ 6816 32 (by decide +kernel)
private theorem section6848 : DropInterval profile108 columns108 6848 6880 :=
  drop_interval_of_check _ _ 6848 32 (by decide +kernel)
private theorem section6880 : DropInterval profile108 columns108 6880 6912 :=
  drop_interval_of_check _ _ 6880 32 (by decide +kernel)
theorem drop_108_6656 : DropInterval profile108 columns108 6656 6912 :=
  (drop_interval_join (drop_interval_join (drop_interval_join section6656 section6688) (drop_interval_join section6720 section6752)) (drop_interval_join (drop_interval_join section6784 section6816) (drop_interval_join section6848 section6880)))
#print axioms drop_108_6656
end Erdos151.Order67.RankTwelveProfile
