import Order67ThirteenHighTwelveDiscard118Data

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 32000
set_option maxHeartbeats 0
private theorem h4608 : DiscardInterval discardProfile118 discardTable118 4608 4640 :=
  discard_interval_of_check _ _ 4608 32 (by decide +kernel)
private theorem h4640 : DiscardInterval discardProfile118 discardTable118 4640 4672 :=
  discard_interval_of_check _ _ 4640 32 (by decide +kernel)
private theorem h4672 : DiscardInterval discardProfile118 discardTable118 4672 4704 :=
  discard_interval_of_check _ _ 4672 32 (by decide +kernel)
private theorem h4704 : DiscardInterval discardProfile118 discardTable118 4704 4736 :=
  discard_interval_of_check _ _ 4704 32 (by decide +kernel)
private theorem h4736 : DiscardInterval discardProfile118 discardTable118 4736 4768 :=
  discard_interval_of_check _ _ 4736 32 (by decide +kernel)
private theorem h4768 : DiscardInterval discardProfile118 discardTable118 4768 4800 :=
  discard_interval_of_check _ _ 4768 32 (by decide +kernel)
private theorem h4800 : DiscardInterval discardProfile118 discardTable118 4800 4832 :=
  discard_interval_of_check _ _ 4800 32 (by decide +kernel)
private theorem h4832 : DiscardInterval discardProfile118 discardTable118 4832 4864 :=
  discard_interval_of_check _ _ 4832 32 (by decide +kernel)
theorem discard_118_from_4608 : DiscardInterval discardProfile118 discardTable118 4608 4864 :=
  (discard_interval_join (discard_interval_join (discard_interval_join h4608 h4640) (discard_interval_join h4672 h4704)) (discard_interval_join (discard_interval_join h4736 h4768) (discard_interval_join h4800 h4832)))
#print axioms discard_118_from_4608
end Erdos151.Order67.RankTwelveProfile
