import Order67ThirteenHighTwelveProfileDropRecords

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private theorem section0 : DropInterval profile107 columns107 0 32 :=
  drop_interval_of_check _ _ 0 32 (by decide +kernel)
private theorem section32 : DropInterval profile107 columns107 32 64 :=
  drop_interval_of_check _ _ 32 32 (by decide +kernel)
private theorem section64 : DropInterval profile107 columns107 64 96 :=
  drop_interval_of_check _ _ 64 32 (by decide +kernel)
private theorem section96 : DropInterval profile107 columns107 96 128 :=
  drop_interval_of_check _ _ 96 32 (by decide +kernel)
private theorem section128 : DropInterval profile107 columns107 128 160 :=
  drop_interval_of_check _ _ 128 32 (by decide +kernel)
private theorem section160 : DropInterval profile107 columns107 160 192 :=
  drop_interval_of_check _ _ 160 32 (by decide +kernel)
private theorem section192 : DropInterval profile107 columns107 192 224 :=
  drop_interval_of_check _ _ 192 32 (by decide +kernel)
private theorem section224 : DropInterval profile107 columns107 224 256 :=
  drop_interval_of_check _ _ 224 32 (by decide +kernel)
theorem drop_107_0 : DropInterval profile107 columns107 0 256 :=
  (drop_interval_join (drop_interval_join (drop_interval_join section0 section32) (drop_interval_join section64 section96)) (drop_interval_join (drop_interval_join section128 section160) (drop_interval_join section192 section224)))
#print axioms drop_107_0
end Erdos151.Order67.RankTwelveProfile
