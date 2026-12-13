import Order67ThirteenHighTwelveDiscard122Data

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 32000
set_option maxHeartbeats 0
private theorem h6400 : DiscardInterval discardProfile122 discardTable122 6400 6432 :=
  discard_interval_of_check _ _ 6400 32 (by decide +kernel)
private theorem h6432 : DiscardInterval discardProfile122 discardTable122 6432 6464 :=
  discard_interval_of_check _ _ 6432 32 (by decide +kernel)
private theorem h6464 : DiscardInterval discardProfile122 discardTable122 6464 6496 :=
  discard_interval_of_check _ _ 6464 32 (by decide +kernel)
private theorem h6496 : DiscardInterval discardProfile122 discardTable122 6496 6528 :=
  discard_interval_of_check _ _ 6496 32 (by decide +kernel)
private theorem h6528 : DiscardInterval discardProfile122 discardTable122 6528 6560 :=
  discard_interval_of_check _ _ 6528 32 (by decide +kernel)
private theorem h6560 : DiscardInterval discardProfile122 discardTable122 6560 6592 :=
  discard_interval_of_check _ _ 6560 32 (by decide +kernel)
private theorem h6592 : DiscardInterval discardProfile122 discardTable122 6592 6624 :=
  discard_interval_of_check _ _ 6592 32 (by decide +kernel)
private theorem h6624 : DiscardInterval discardProfile122 discardTable122 6624 6656 :=
  discard_interval_of_check _ _ 6624 32 (by decide +kernel)
theorem discard_122_from_6400 : DiscardInterval discardProfile122 discardTable122 6400 6656 :=
  (discard_interval_join (discard_interval_join (discard_interval_join h6400 h6432) (discard_interval_join h6464 h6496)) (discard_interval_join (discard_interval_join h6528 h6560) (discard_interval_join h6592 h6624)))
#print axioms discard_122_from_6400
end Erdos151.Order67.RankTwelveProfile
