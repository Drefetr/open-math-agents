import Order67ThirteenHighTwelveProfileDropRecords

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private theorem section768 : DropInterval profile107 columns107 768 800 :=
  drop_interval_of_check _ _ 768 32 (by decide +kernel)
private theorem section800 : DropInterval profile107 columns107 800 832 :=
  drop_interval_of_check _ _ 800 32 (by decide +kernel)
private theorem section832 : DropInterval profile107 columns107 832 864 :=
  drop_interval_of_check _ _ 832 32 (by decide +kernel)
private theorem section864 : DropInterval profile107 columns107 864 896 :=
  drop_interval_of_check _ _ 864 32 (by decide +kernel)
private theorem section896 : DropInterval profile107 columns107 896 928 :=
  drop_interval_of_check _ _ 896 32 (by decide +kernel)
private theorem section928 : DropInterval profile107 columns107 928 960 :=
  drop_interval_of_check _ _ 928 32 (by decide +kernel)
private theorem section960 : DropInterval profile107 columns107 960 992 :=
  drop_interval_of_check _ _ 960 32 (by decide +kernel)
private theorem section992 : DropInterval profile107 columns107 992 1024 :=
  drop_interval_of_check _ _ 992 32 (by decide +kernel)
theorem drop_107_768 : DropInterval profile107 columns107 768 1024 :=
  (drop_interval_join (drop_interval_join (drop_interval_join section768 section800) (drop_interval_join section832 section864)) (drop_interval_join (drop_interval_join section896 section928) (drop_interval_join section960 section992)))
#print axioms drop_107_768
end Erdos151.Order67.RankTwelveProfile
