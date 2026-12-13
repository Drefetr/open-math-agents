import Order67ThirteenHighTwelveDiscard122Data

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 32000
set_option maxHeartbeats 0
private theorem h6144 : DiscardInterval discardProfile122 discardTable122 6144 6176 :=
  discard_interval_of_check _ _ 6144 32 (by decide +kernel)
private theorem h6176 : DiscardInterval discardProfile122 discardTable122 6176 6208 :=
  discard_interval_of_check _ _ 6176 32 (by decide +kernel)
private theorem h6208 : DiscardInterval discardProfile122 discardTable122 6208 6240 :=
  discard_interval_of_check _ _ 6208 32 (by decide +kernel)
private theorem h6240 : DiscardInterval discardProfile122 discardTable122 6240 6272 :=
  discard_interval_of_check _ _ 6240 32 (by decide +kernel)
private theorem h6272 : DiscardInterval discardProfile122 discardTable122 6272 6304 :=
  discard_interval_of_check _ _ 6272 32 (by decide +kernel)
private theorem h6304 : DiscardInterval discardProfile122 discardTable122 6304 6336 :=
  discard_interval_of_check _ _ 6304 32 (by decide +kernel)
private theorem h6336 : DiscardInterval discardProfile122 discardTable122 6336 6368 :=
  discard_interval_of_check _ _ 6336 32 (by decide +kernel)
private theorem h6368 : DiscardInterval discardProfile122 discardTable122 6368 6400 :=
  discard_interval_of_check _ _ 6368 32 (by decide +kernel)
theorem discard_122_from_6144 : DiscardInterval discardProfile122 discardTable122 6144 6400 :=
  (discard_interval_join (discard_interval_join (discard_interval_join h6144 h6176) (discard_interval_join h6208 h6240)) (discard_interval_join (discard_interval_join h6272 h6304) (discard_interval_join h6336 h6368)))
#print axioms discard_122_from_6144
end Erdos151.Order67.RankTwelveProfile
