import Order67ThirteenHighTwelveDiscard118Data

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 32000
set_option maxHeartbeats 0
private theorem h3072 : DiscardInterval discardProfile118 discardTable118 3072 3104 :=
  discard_interval_of_check _ _ 3072 32 (by decide +kernel)
private theorem h3104 : DiscardInterval discardProfile118 discardTable118 3104 3136 :=
  discard_interval_of_check _ _ 3104 32 (by decide +kernel)
private theorem h3136 : DiscardInterval discardProfile118 discardTable118 3136 3168 :=
  discard_interval_of_check _ _ 3136 32 (by decide +kernel)
private theorem h3168 : DiscardInterval discardProfile118 discardTable118 3168 3200 :=
  discard_interval_of_check _ _ 3168 32 (by decide +kernel)
private theorem h3200 : DiscardInterval discardProfile118 discardTable118 3200 3232 :=
  discard_interval_of_check _ _ 3200 32 (by decide +kernel)
private theorem h3232 : DiscardInterval discardProfile118 discardTable118 3232 3264 :=
  discard_interval_of_check _ _ 3232 32 (by decide +kernel)
private theorem h3264 : DiscardInterval discardProfile118 discardTable118 3264 3296 :=
  discard_interval_of_check _ _ 3264 32 (by decide +kernel)
private theorem h3296 : DiscardInterval discardProfile118 discardTable118 3296 3328 :=
  discard_interval_of_check _ _ 3296 32 (by decide +kernel)
theorem discard_118_from_3072 : DiscardInterval discardProfile118 discardTable118 3072 3328 :=
  (discard_interval_join (discard_interval_join (discard_interval_join h3072 h3104) (discard_interval_join h3136 h3168)) (discard_interval_join (discard_interval_join h3200 h3232) (discard_interval_join h3264 h3296)))
#print axioms discard_118_from_3072
end Erdos151.Order67.RankTwelveProfile
