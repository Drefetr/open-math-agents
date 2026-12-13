import Order67ThirteenHighTwelveDiscard122Data

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 32000
set_option maxHeartbeats 0
private theorem h4096 : DiscardInterval discardProfile122 discardTable122 4096 4128 :=
  discard_interval_of_check _ _ 4096 32 (by decide +kernel)
private theorem h4128 : DiscardInterval discardProfile122 discardTable122 4128 4160 :=
  discard_interval_of_check _ _ 4128 32 (by decide +kernel)
private theorem h4160 : DiscardInterval discardProfile122 discardTable122 4160 4192 :=
  discard_interval_of_check _ _ 4160 32 (by decide +kernel)
private theorem h4192 : DiscardInterval discardProfile122 discardTable122 4192 4224 :=
  discard_interval_of_check _ _ 4192 32 (by decide +kernel)
private theorem h4224 : DiscardInterval discardProfile122 discardTable122 4224 4256 :=
  discard_interval_of_check _ _ 4224 32 (by decide +kernel)
private theorem h4256 : DiscardInterval discardProfile122 discardTable122 4256 4288 :=
  discard_interval_of_check _ _ 4256 32 (by decide +kernel)
private theorem h4288 : DiscardInterval discardProfile122 discardTable122 4288 4320 :=
  discard_interval_of_check _ _ 4288 32 (by decide +kernel)
private theorem h4320 : DiscardInterval discardProfile122 discardTable122 4320 4352 :=
  discard_interval_of_check _ _ 4320 32 (by decide +kernel)
theorem discard_122_from_4096 : DiscardInterval discardProfile122 discardTable122 4096 4352 :=
  (discard_interval_join (discard_interval_join (discard_interval_join h4096 h4128) (discard_interval_join h4160 h4192)) (discard_interval_join (discard_interval_join h4224 h4256) (discard_interval_join h4288 h4320)))
#print axioms discard_122_from_4096
end Erdos151.Order67.RankTwelveProfile
