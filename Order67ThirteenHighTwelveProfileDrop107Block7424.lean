import Order67ThirteenHighTwelveProfileDropRecords

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private theorem section7424 : DropInterval profile107 columns107 7424 7456 :=
  drop_interval_of_check _ _ 7424 32 (by decide +kernel)
private theorem section7456 : DropInterval profile107 columns107 7456 7488 :=
  drop_interval_of_check _ _ 7456 32 (by decide +kernel)
private theorem section7488 : DropInterval profile107 columns107 7488 7520 :=
  drop_interval_of_check _ _ 7488 32 (by decide +kernel)
private theorem section7520 : DropInterval profile107 columns107 7520 7552 :=
  drop_interval_of_check _ _ 7520 32 (by decide +kernel)
private theorem section7552 : DropInterval profile107 columns107 7552 7584 :=
  drop_interval_of_check _ _ 7552 32 (by decide +kernel)
private theorem section7584 : DropInterval profile107 columns107 7584 7616 :=
  drop_interval_of_check _ _ 7584 32 (by decide +kernel)
private theorem section7616 : DropInterval profile107 columns107 7616 7648 :=
  drop_interval_of_check _ _ 7616 32 (by decide +kernel)
private theorem section7648 : DropInterval profile107 columns107 7648 7680 :=
  drop_interval_of_check _ _ 7648 32 (by decide +kernel)
theorem drop_107_7424 : DropInterval profile107 columns107 7424 7680 :=
  (drop_interval_join (drop_interval_join (drop_interval_join section7424 section7456) (drop_interval_join section7488 section7520)) (drop_interval_join (drop_interval_join section7552 section7584) (drop_interval_join section7616 section7648)))
#print axioms drop_107_7424
end Erdos151.Order67.RankTwelveProfile
