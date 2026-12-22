import Order67ThirteenHighTwelveDiscard122Data

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 32000
set_option maxHeartbeats 0
private theorem h7680 : DiscardInterval discardProfile122 discardTable122 7680 7712 :=
  discard_interval_of_check _ _ 7680 32 (by decide +kernel)
private theorem h7712 : DiscardInterval discardProfile122 discardTable122 7712 7744 :=
  discard_interval_of_check _ _ 7712 32 (by decide +kernel)
private theorem h7744 : DiscardInterval discardProfile122 discardTable122 7744 7776 :=
  discard_interval_of_check _ _ 7744 32 (by decide +kernel)
private theorem h7776 : DiscardInterval discardProfile122 discardTable122 7776 7808 :=
  discard_interval_of_check _ _ 7776 32 (by decide +kernel)
private theorem h7808 : DiscardInterval discardProfile122 discardTable122 7808 7840 :=
  discard_interval_of_check _ _ 7808 32 (by decide +kernel)
private theorem h7840 : DiscardInterval discardProfile122 discardTable122 7840 7872 :=
  discard_interval_of_check _ _ 7840 32 (by decide +kernel)
private theorem h7872 : DiscardInterval discardProfile122 discardTable122 7872 7904 :=
  discard_interval_of_check _ _ 7872 32 (by decide +kernel)
private theorem h7904 : DiscardInterval discardProfile122 discardTable122 7904 7936 :=
  discard_interval_of_check _ _ 7904 32 (by decide +kernel)
theorem discard_122_from_7680 : DiscardInterval discardProfile122 discardTable122 7680 7936 :=
  (discard_interval_join (discard_interval_join (discard_interval_join h7680 h7712) (discard_interval_join h7744 h7776)) (discard_interval_join (discard_interval_join h7808 h7840) (discard_interval_join h7872 h7904)))
#print axioms discard_122_from_7680
end Erdos151.Order67.RankTwelveProfile
