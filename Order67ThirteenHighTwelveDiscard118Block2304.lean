import Order67ThirteenHighTwelveDiscard118Data

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 32000
set_option maxHeartbeats 0
private theorem h2304 : DiscardInterval discardProfile118 discardTable118 2304 2336 :=
  discard_interval_of_check _ _ 2304 32 (by decide +kernel)
private theorem h2336 : DiscardInterval discardProfile118 discardTable118 2336 2368 :=
  discard_interval_of_check _ _ 2336 32 (by decide +kernel)
private theorem h2368 : DiscardInterval discardProfile118 discardTable118 2368 2400 :=
  discard_interval_of_check _ _ 2368 32 (by decide +kernel)
private theorem h2400 : DiscardInterval discardProfile118 discardTable118 2400 2432 :=
  discard_interval_of_check _ _ 2400 32 (by decide +kernel)
private theorem h2432 : DiscardInterval discardProfile118 discardTable118 2432 2464 :=
  discard_interval_of_check _ _ 2432 32 (by decide +kernel)
private theorem h2464 : DiscardInterval discardProfile118 discardTable118 2464 2496 :=
  discard_interval_of_check _ _ 2464 32 (by decide +kernel)
private theorem h2496 : DiscardInterval discardProfile118 discardTable118 2496 2528 :=
  discard_interval_of_check _ _ 2496 32 (by decide +kernel)
private theorem h2528 : DiscardInterval discardProfile118 discardTable118 2528 2560 :=
  discard_interval_of_check _ _ 2528 32 (by decide +kernel)
theorem discard_118_from_2304 : DiscardInterval discardProfile118 discardTable118 2304 2560 :=
  (discard_interval_join (discard_interval_join (discard_interval_join h2304 h2336) (discard_interval_join h2368 h2400)) (discard_interval_join (discard_interval_join h2432 h2464) (discard_interval_join h2496 h2528)))
#print axioms discard_118_from_2304
end Erdos151.Order67.RankTwelveProfile
