import Order67ThirteenHighTwelveProfileDropRecords

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private theorem section7680 : DropInterval profile107 columns107 7680 7712 :=
  drop_interval_of_check _ _ 7680 32 (by decide +kernel)
private theorem section7712 : DropInterval profile107 columns107 7712 7744 :=
  drop_interval_of_check _ _ 7712 32 (by decide +kernel)
private theorem section7744 : DropInterval profile107 columns107 7744 7776 :=
  drop_interval_of_check _ _ 7744 32 (by decide +kernel)
private theorem section7776 : DropInterval profile107 columns107 7776 7808 :=
  drop_interval_of_check _ _ 7776 32 (by decide +kernel)
private theorem section7808 : DropInterval profile107 columns107 7808 7840 :=
  drop_interval_of_check _ _ 7808 32 (by decide +kernel)
private theorem section7840 : DropInterval profile107 columns107 7840 7872 :=
  drop_interval_of_check _ _ 7840 32 (by decide +kernel)
private theorem section7872 : DropInterval profile107 columns107 7872 7904 :=
  drop_interval_of_check _ _ 7872 32 (by decide +kernel)
private theorem section7904 : DropInterval profile107 columns107 7904 7936 :=
  drop_interval_of_check _ _ 7904 32 (by decide +kernel)
theorem drop_107_7680 : DropInterval profile107 columns107 7680 7936 :=
  (drop_interval_join (drop_interval_join (drop_interval_join section7680 section7712) (drop_interval_join section7744 section7776)) (drop_interval_join (drop_interval_join section7808 section7840) (drop_interval_join section7872 section7904)))
#print axioms drop_107_7680
end Erdos151.Order67.RankTwelveProfile
