import Order67ThirteenHighTwelveDiscard118Data

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 32000
set_option maxHeartbeats 0
private theorem h512 : DiscardInterval discardProfile118 discardTable118 512 544 :=
  discard_interval_of_check _ _ 512 32 (by decide +kernel)
private theorem h544 : DiscardInterval discardProfile118 discardTable118 544 576 :=
  discard_interval_of_check _ _ 544 32 (by decide +kernel)
private theorem h576 : DiscardInterval discardProfile118 discardTable118 576 608 :=
  discard_interval_of_check _ _ 576 32 (by decide +kernel)
private theorem h608 : DiscardInterval discardProfile118 discardTable118 608 640 :=
  discard_interval_of_check _ _ 608 32 (by decide +kernel)
private theorem h640 : DiscardInterval discardProfile118 discardTable118 640 672 :=
  discard_interval_of_check _ _ 640 32 (by decide +kernel)
private theorem h672 : DiscardInterval discardProfile118 discardTable118 672 704 :=
  discard_interval_of_check _ _ 672 32 (by decide +kernel)
private theorem h704 : DiscardInterval discardProfile118 discardTable118 704 736 :=
  discard_interval_of_check _ _ 704 32 (by decide +kernel)
private theorem h736 : DiscardInterval discardProfile118 discardTable118 736 768 :=
  discard_interval_of_check _ _ 736 32 (by decide +kernel)
theorem discard_118_from_512 : DiscardInterval discardProfile118 discardTable118 512 768 :=
  (discard_interval_join (discard_interval_join (discard_interval_join h512 h544) (discard_interval_join h576 h608)) (discard_interval_join (discard_interval_join h640 h672) (discard_interval_join h704 h736)))
#print axioms discard_118_from_512
end Erdos151.Order67.RankTwelveProfile
