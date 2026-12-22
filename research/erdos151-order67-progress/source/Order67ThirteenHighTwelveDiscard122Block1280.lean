import Order67ThirteenHighTwelveDiscard122Data

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 32000
set_option maxHeartbeats 0
private theorem h1280 : DiscardInterval discardProfile122 discardTable122 1280 1312 :=
  discard_interval_of_check _ _ 1280 32 (by decide +kernel)
private theorem h1312 : DiscardInterval discardProfile122 discardTable122 1312 1344 :=
  discard_interval_of_check _ _ 1312 32 (by decide +kernel)
private theorem h1344 : DiscardInterval discardProfile122 discardTable122 1344 1376 :=
  discard_interval_of_check _ _ 1344 32 (by decide +kernel)
private theorem h1376 : DiscardInterval discardProfile122 discardTable122 1376 1408 :=
  discard_interval_of_check _ _ 1376 32 (by decide +kernel)
private theorem h1408 : DiscardInterval discardProfile122 discardTable122 1408 1440 :=
  discard_interval_of_check _ _ 1408 32 (by decide +kernel)
private theorem h1440 : DiscardInterval discardProfile122 discardTable122 1440 1472 :=
  discard_interval_of_check _ _ 1440 32 (by decide +kernel)
private theorem h1472 : DiscardInterval discardProfile122 discardTable122 1472 1504 :=
  discard_interval_of_check _ _ 1472 32 (by decide +kernel)
private theorem h1504 : DiscardInterval discardProfile122 discardTable122 1504 1536 :=
  discard_interval_of_check _ _ 1504 32 (by decide +kernel)
theorem discard_122_from_1280 : DiscardInterval discardProfile122 discardTable122 1280 1536 :=
  (discard_interval_join (discard_interval_join (discard_interval_join h1280 h1312) (discard_interval_join h1344 h1376)) (discard_interval_join (discard_interval_join h1408 h1440) (discard_interval_join h1472 h1504)))
#print axioms discard_122_from_1280
end Erdos151.Order67.RankTwelveProfile
