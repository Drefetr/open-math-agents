import Order67ThirteenHighTwelveDiscard118Data

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 32000
set_option maxHeartbeats 0
private theorem h1024 : DiscardInterval discardProfile118 discardTable118 1024 1056 :=
  discard_interval_of_check _ _ 1024 32 (by decide +kernel)
private theorem h1056 : DiscardInterval discardProfile118 discardTable118 1056 1088 :=
  discard_interval_of_check _ _ 1056 32 (by decide +kernel)
private theorem h1088 : DiscardInterval discardProfile118 discardTable118 1088 1120 :=
  discard_interval_of_check _ _ 1088 32 (by decide +kernel)
private theorem h1120 : DiscardInterval discardProfile118 discardTable118 1120 1152 :=
  discard_interval_of_check _ _ 1120 32 (by decide +kernel)
private theorem h1152 : DiscardInterval discardProfile118 discardTable118 1152 1184 :=
  discard_interval_of_check _ _ 1152 32 (by decide +kernel)
private theorem h1184 : DiscardInterval discardProfile118 discardTable118 1184 1216 :=
  discard_interval_of_check _ _ 1184 32 (by decide +kernel)
private theorem h1216 : DiscardInterval discardProfile118 discardTable118 1216 1248 :=
  discard_interval_of_check _ _ 1216 32 (by decide +kernel)
private theorem h1248 : DiscardInterval discardProfile118 discardTable118 1248 1280 :=
  discard_interval_of_check _ _ 1248 32 (by decide +kernel)
theorem discard_118_from_1024 : DiscardInterval discardProfile118 discardTable118 1024 1280 :=
  (discard_interval_join (discard_interval_join (discard_interval_join h1024 h1056) (discard_interval_join h1088 h1120)) (discard_interval_join (discard_interval_join h1152 h1184) (discard_interval_join h1216 h1248)))
#print axioms discard_118_from_1024
end Erdos151.Order67.RankTwelveProfile
