import Order67ThirteenHighTwelveDiscard122Data

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 32000
set_option maxHeartbeats 0
private theorem h2048 : DiscardInterval discardProfile122 discardTable122 2048 2080 :=
  discard_interval_of_check _ _ 2048 32 (by decide +kernel)
private theorem h2080 : DiscardInterval discardProfile122 discardTable122 2080 2112 :=
  discard_interval_of_check _ _ 2080 32 (by decide +kernel)
private theorem h2112 : DiscardInterval discardProfile122 discardTable122 2112 2144 :=
  discard_interval_of_check _ _ 2112 32 (by decide +kernel)
private theorem h2144 : DiscardInterval discardProfile122 discardTable122 2144 2176 :=
  discard_interval_of_check _ _ 2144 32 (by decide +kernel)
private theorem h2176 : DiscardInterval discardProfile122 discardTable122 2176 2208 :=
  discard_interval_of_check _ _ 2176 32 (by decide +kernel)
private theorem h2208 : DiscardInterval discardProfile122 discardTable122 2208 2240 :=
  discard_interval_of_check _ _ 2208 32 (by decide +kernel)
private theorem h2240 : DiscardInterval discardProfile122 discardTable122 2240 2272 :=
  discard_interval_of_check _ _ 2240 32 (by decide +kernel)
private theorem h2272 : DiscardInterval discardProfile122 discardTable122 2272 2304 :=
  discard_interval_of_check _ _ 2272 32 (by decide +kernel)
theorem discard_122_from_2048 : DiscardInterval discardProfile122 discardTable122 2048 2304 :=
  (discard_interval_join (discard_interval_join (discard_interval_join h2048 h2080) (discard_interval_join h2112 h2144)) (discard_interval_join (discard_interval_join h2176 h2208) (discard_interval_join h2240 h2272)))
#print axioms discard_122_from_2048
end Erdos151.Order67.RankTwelveProfile
