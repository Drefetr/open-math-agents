import Order67ThirteenHighTwelveProfileDropRecords

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private theorem section5888 : DropInterval profile107 columns107 5888 5920 :=
  drop_interval_of_check _ _ 5888 32 (by decide +kernel)
private theorem section5920 : DropInterval profile107 columns107 5920 5952 :=
  drop_interval_of_check _ _ 5920 32 (by decide +kernel)
private theorem section5952 : DropInterval profile107 columns107 5952 5984 :=
  drop_interval_of_check _ _ 5952 32 (by decide +kernel)
private theorem section5984 : DropInterval profile107 columns107 5984 6016 :=
  drop_interval_of_check _ _ 5984 32 (by decide +kernel)
private theorem section6016 : DropInterval profile107 columns107 6016 6048 :=
  drop_interval_of_check _ _ 6016 32 (by decide +kernel)
private theorem section6048 : DropInterval profile107 columns107 6048 6080 :=
  drop_interval_of_check _ _ 6048 32 (by decide +kernel)
private theorem section6080 : DropInterval profile107 columns107 6080 6112 :=
  drop_interval_of_check _ _ 6080 32 (by decide +kernel)
private theorem section6112 : DropInterval profile107 columns107 6112 6144 :=
  drop_interval_of_check _ _ 6112 32 (by decide +kernel)
theorem drop_107_5888 : DropInterval profile107 columns107 5888 6144 :=
  (drop_interval_join (drop_interval_join (drop_interval_join section5888 section5920) (drop_interval_join section5952 section5984)) (drop_interval_join (drop_interval_join section6016 section6048) (drop_interval_join section6080 section6112)))
#print axioms drop_107_5888
end Erdos151.Order67.RankTwelveProfile
