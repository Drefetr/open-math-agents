import Order67ThirteenHighTwelveDiscard118Data

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 32000
set_option maxHeartbeats 0
private theorem h4864 : DiscardInterval discardProfile118 discardTable118 4864 4896 :=
  discard_interval_of_check _ _ 4864 32 (by decide +kernel)
private theorem h4896 : DiscardInterval discardProfile118 discardTable118 4896 4928 :=
  discard_interval_of_check _ _ 4896 32 (by decide +kernel)
private theorem h4928 : DiscardInterval discardProfile118 discardTable118 4928 4960 :=
  discard_interval_of_check _ _ 4928 32 (by decide +kernel)
private theorem h4960 : DiscardInterval discardProfile118 discardTable118 4960 4992 :=
  discard_interval_of_check _ _ 4960 32 (by decide +kernel)
private theorem h4992 : DiscardInterval discardProfile118 discardTable118 4992 5024 :=
  discard_interval_of_check _ _ 4992 32 (by decide +kernel)
private theorem h5024 : DiscardInterval discardProfile118 discardTable118 5024 5056 :=
  discard_interval_of_check _ _ 5024 32 (by decide +kernel)
private theorem h5056 : DiscardInterval discardProfile118 discardTable118 5056 5088 :=
  discard_interval_of_check _ _ 5056 32 (by decide +kernel)
private theorem h5088 : DiscardInterval discardProfile118 discardTable118 5088 5120 :=
  discard_interval_of_check _ _ 5088 32 (by decide +kernel)
theorem discard_118_from_4864 : DiscardInterval discardProfile118 discardTable118 4864 5120 :=
  (discard_interval_join (discard_interval_join (discard_interval_join h4864 h4896) (discard_interval_join h4928 h4960)) (discard_interval_join (discard_interval_join h4992 h5024) (discard_interval_join h5056 h5088)))
#print axioms discard_118_from_4864
end Erdos151.Order67.RankTwelveProfile
