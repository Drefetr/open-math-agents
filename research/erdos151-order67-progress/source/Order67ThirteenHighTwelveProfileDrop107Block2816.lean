import Order67ThirteenHighTwelveProfileDropRecords

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private theorem section2816 : DropInterval profile107 columns107 2816 2848 :=
  drop_interval_of_check _ _ 2816 32 (by decide +kernel)
private theorem section2848 : DropInterval profile107 columns107 2848 2880 :=
  drop_interval_of_check _ _ 2848 32 (by decide +kernel)
private theorem section2880 : DropInterval profile107 columns107 2880 2912 :=
  drop_interval_of_check _ _ 2880 32 (by decide +kernel)
private theorem section2912 : DropInterval profile107 columns107 2912 2944 :=
  drop_interval_of_check _ _ 2912 32 (by decide +kernel)
private theorem section2944 : DropInterval profile107 columns107 2944 2976 :=
  drop_interval_of_check _ _ 2944 32 (by decide +kernel)
private theorem section2976 : DropInterval profile107 columns107 2976 3008 :=
  drop_interval_of_check _ _ 2976 32 (by decide +kernel)
private theorem section3008 : DropInterval profile107 columns107 3008 3040 :=
  drop_interval_of_check _ _ 3008 32 (by decide +kernel)
private theorem section3040 : DropInterval profile107 columns107 3040 3072 :=
  drop_interval_of_check _ _ 3040 32 (by decide +kernel)
theorem drop_107_2816 : DropInterval profile107 columns107 2816 3072 :=
  (drop_interval_join (drop_interval_join (drop_interval_join section2816 section2848) (drop_interval_join section2880 section2912)) (drop_interval_join (drop_interval_join section2944 section2976) (drop_interval_join section3008 section3040)))
#print axioms drop_107_2816
end Erdos151.Order67.RankTwelveProfile
