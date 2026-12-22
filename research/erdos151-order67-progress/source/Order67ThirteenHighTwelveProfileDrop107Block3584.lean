import Order67ThirteenHighTwelveProfileDropRecords

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private theorem section3584 : DropInterval profile107 columns107 3584 3616 :=
  drop_interval_of_check _ _ 3584 32 (by decide +kernel)
private theorem section3616 : DropInterval profile107 columns107 3616 3648 :=
  drop_interval_of_check _ _ 3616 32 (by decide +kernel)
private theorem section3648 : DropInterval profile107 columns107 3648 3680 :=
  drop_interval_of_check _ _ 3648 32 (by decide +kernel)
private theorem section3680 : DropInterval profile107 columns107 3680 3712 :=
  drop_interval_of_check _ _ 3680 32 (by decide +kernel)
private theorem section3712 : DropInterval profile107 columns107 3712 3744 :=
  drop_interval_of_check _ _ 3712 32 (by decide +kernel)
private theorem section3744 : DropInterval profile107 columns107 3744 3776 :=
  drop_interval_of_check _ _ 3744 32 (by decide +kernel)
private theorem section3776 : DropInterval profile107 columns107 3776 3808 :=
  drop_interval_of_check _ _ 3776 32 (by decide +kernel)
private theorem section3808 : DropInterval profile107 columns107 3808 3840 :=
  drop_interval_of_check _ _ 3808 32 (by decide +kernel)
theorem drop_107_3584 : DropInterval profile107 columns107 3584 3840 :=
  (drop_interval_join (drop_interval_join (drop_interval_join section3584 section3616) (drop_interval_join section3648 section3680)) (drop_interval_join (drop_interval_join section3712 section3744) (drop_interval_join section3776 section3808)))
#print axioms drop_107_3584
end Erdos151.Order67.RankTwelveProfile
