import Order67ThirteenHighTwelveDiscard122Data

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 32000
set_option maxHeartbeats 0
private theorem h3584 : DiscardInterval discardProfile122 discardTable122 3584 3616 :=
  discard_interval_of_check _ _ 3584 32 (by decide +kernel)
private theorem h3616 : DiscardInterval discardProfile122 discardTable122 3616 3648 :=
  discard_interval_of_check _ _ 3616 32 (by decide +kernel)
private theorem h3648 : DiscardInterval discardProfile122 discardTable122 3648 3680 :=
  discard_interval_of_check _ _ 3648 32 (by decide +kernel)
private theorem h3680 : DiscardInterval discardProfile122 discardTable122 3680 3712 :=
  discard_interval_of_check _ _ 3680 32 (by decide +kernel)
private theorem h3712 : DiscardInterval discardProfile122 discardTable122 3712 3744 :=
  discard_interval_of_check _ _ 3712 32 (by decide +kernel)
private theorem h3744 : DiscardInterval discardProfile122 discardTable122 3744 3776 :=
  discard_interval_of_check _ _ 3744 32 (by decide +kernel)
private theorem h3776 : DiscardInterval discardProfile122 discardTable122 3776 3808 :=
  discard_interval_of_check _ _ 3776 32 (by decide +kernel)
private theorem h3808 : DiscardInterval discardProfile122 discardTable122 3808 3840 :=
  discard_interval_of_check _ _ 3808 32 (by decide +kernel)
theorem discard_122_from_3584 : DiscardInterval discardProfile122 discardTable122 3584 3840 :=
  (discard_interval_join (discard_interval_join (discard_interval_join h3584 h3616) (discard_interval_join h3648 h3680)) (discard_interval_join (discard_interval_join h3712 h3744) (discard_interval_join h3776 h3808)))
#print axioms discard_122_from_3584
end Erdos151.Order67.RankTwelveProfile
