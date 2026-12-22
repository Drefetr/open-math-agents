import Order67ThirteenHighTwelveDiscard118Data

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 32000
set_option maxHeartbeats 0
private theorem h5632 : DiscardInterval discardProfile118 discardTable118 5632 5664 :=
  discard_interval_of_check _ _ 5632 32 (by decide +kernel)
private theorem h5664 : DiscardInterval discardProfile118 discardTable118 5664 5696 :=
  discard_interval_of_check _ _ 5664 32 (by decide +kernel)
private theorem h5696 : DiscardInterval discardProfile118 discardTable118 5696 5728 :=
  discard_interval_of_check _ _ 5696 32 (by decide +kernel)
private theorem h5728 : DiscardInterval discardProfile118 discardTable118 5728 5760 :=
  discard_interval_of_check _ _ 5728 32 (by decide +kernel)
private theorem h5760 : DiscardInterval discardProfile118 discardTable118 5760 5792 :=
  discard_interval_of_check _ _ 5760 32 (by decide +kernel)
private theorem h5792 : DiscardInterval discardProfile118 discardTable118 5792 5824 :=
  discard_interval_of_check _ _ 5792 32 (by decide +kernel)
private theorem h5824 : DiscardInterval discardProfile118 discardTable118 5824 5856 :=
  discard_interval_of_check _ _ 5824 32 (by decide +kernel)
private theorem h5856 : DiscardInterval discardProfile118 discardTable118 5856 5888 :=
  discard_interval_of_check _ _ 5856 32 (by decide +kernel)
theorem discard_118_from_5632 : DiscardInterval discardProfile118 discardTable118 5632 5888 :=
  (discard_interval_join (discard_interval_join (discard_interval_join h5632 h5664) (discard_interval_join h5696 h5728)) (discard_interval_join (discard_interval_join h5760 h5792) (discard_interval_join h5824 h5856)))
#print axioms discard_118_from_5632
end Erdos151.Order67.RankTwelveProfile
