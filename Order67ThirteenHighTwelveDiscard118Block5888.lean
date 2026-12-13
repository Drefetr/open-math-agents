import Order67ThirteenHighTwelveDiscard118Data

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 32000
set_option maxHeartbeats 0
private theorem h5888 : DiscardInterval discardProfile118 discardTable118 5888 5920 :=
  discard_interval_of_check _ _ 5888 32 (by decide +kernel)
private theorem h5920 : DiscardInterval discardProfile118 discardTable118 5920 5952 :=
  discard_interval_of_check _ _ 5920 32 (by decide +kernel)
private theorem h5952 : DiscardInterval discardProfile118 discardTable118 5952 5984 :=
  discard_interval_of_check _ _ 5952 32 (by decide +kernel)
private theorem h5984 : DiscardInterval discardProfile118 discardTable118 5984 6016 :=
  discard_interval_of_check _ _ 5984 32 (by decide +kernel)
private theorem h6016 : DiscardInterval discardProfile118 discardTable118 6016 6048 :=
  discard_interval_of_check _ _ 6016 32 (by decide +kernel)
private theorem h6048 : DiscardInterval discardProfile118 discardTable118 6048 6080 :=
  discard_interval_of_check _ _ 6048 32 (by decide +kernel)
private theorem h6080 : DiscardInterval discardProfile118 discardTable118 6080 6112 :=
  discard_interval_of_check _ _ 6080 32 (by decide +kernel)
private theorem h6112 : DiscardInterval discardProfile118 discardTable118 6112 6144 :=
  discard_interval_of_check _ _ 6112 32 (by decide +kernel)
theorem discard_118_from_5888 : DiscardInterval discardProfile118 discardTable118 5888 6144 :=
  (discard_interval_join (discard_interval_join (discard_interval_join h5888 h5920) (discard_interval_join h5952 h5984)) (discard_interval_join (discard_interval_join h6016 h6048) (discard_interval_join h6080 h6112)))
#print axioms discard_118_from_5888
end Erdos151.Order67.RankTwelveProfile
