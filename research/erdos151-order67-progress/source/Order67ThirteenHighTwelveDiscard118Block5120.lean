import Order67ThirteenHighTwelveDiscard118Data

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 32000
set_option maxHeartbeats 0
private theorem h5120 : DiscardInterval discardProfile118 discardTable118 5120 5152 :=
  discard_interval_of_check _ _ 5120 32 (by decide +kernel)
private theorem h5152 : DiscardInterval discardProfile118 discardTable118 5152 5184 :=
  discard_interval_of_check _ _ 5152 32 (by decide +kernel)
private theorem h5184 : DiscardInterval discardProfile118 discardTable118 5184 5216 :=
  discard_interval_of_check _ _ 5184 32 (by decide +kernel)
private theorem h5216 : DiscardInterval discardProfile118 discardTable118 5216 5248 :=
  discard_interval_of_check _ _ 5216 32 (by decide +kernel)
private theorem h5248 : DiscardInterval discardProfile118 discardTable118 5248 5280 :=
  discard_interval_of_check _ _ 5248 32 (by decide +kernel)
private theorem h5280 : DiscardInterval discardProfile118 discardTable118 5280 5312 :=
  discard_interval_of_check _ _ 5280 32 (by decide +kernel)
private theorem h5312 : DiscardInterval discardProfile118 discardTable118 5312 5344 :=
  discard_interval_of_check _ _ 5312 32 (by decide +kernel)
private theorem h5344 : DiscardInterval discardProfile118 discardTable118 5344 5376 :=
  discard_interval_of_check _ _ 5344 32 (by decide +kernel)
theorem discard_118_from_5120 : DiscardInterval discardProfile118 discardTable118 5120 5376 :=
  (discard_interval_join (discard_interval_join (discard_interval_join h5120 h5152) (discard_interval_join h5184 h5216)) (discard_interval_join (discard_interval_join h5248 h5280) (discard_interval_join h5312 h5344)))
#print axioms discard_118_from_5120
end Erdos151.Order67.RankTwelveProfile
