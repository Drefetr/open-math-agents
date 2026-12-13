import Order67ThirteenHighTwelveDiscard122Data

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 32000
set_option maxHeartbeats 0
private theorem h2560 : DiscardInterval discardProfile122 discardTable122 2560 2592 :=
  discard_interval_of_check _ _ 2560 32 (by decide +kernel)
private theorem h2592 : DiscardInterval discardProfile122 discardTable122 2592 2624 :=
  discard_interval_of_check _ _ 2592 32 (by decide +kernel)
private theorem h2624 : DiscardInterval discardProfile122 discardTable122 2624 2656 :=
  discard_interval_of_check _ _ 2624 32 (by decide +kernel)
private theorem h2656 : DiscardInterval discardProfile122 discardTable122 2656 2688 :=
  discard_interval_of_check _ _ 2656 32 (by decide +kernel)
private theorem h2688 : DiscardInterval discardProfile122 discardTable122 2688 2720 :=
  discard_interval_of_check _ _ 2688 32 (by decide +kernel)
private theorem h2720 : DiscardInterval discardProfile122 discardTable122 2720 2752 :=
  discard_interval_of_check _ _ 2720 32 (by decide +kernel)
private theorem h2752 : DiscardInterval discardProfile122 discardTable122 2752 2784 :=
  discard_interval_of_check _ _ 2752 32 (by decide +kernel)
private theorem h2784 : DiscardInterval discardProfile122 discardTable122 2784 2816 :=
  discard_interval_of_check _ _ 2784 32 (by decide +kernel)
theorem discard_122_from_2560 : DiscardInterval discardProfile122 discardTable122 2560 2816 :=
  (discard_interval_join (discard_interval_join (discard_interval_join h2560 h2592) (discard_interval_join h2624 h2656)) (discard_interval_join (discard_interval_join h2688 h2720) (discard_interval_join h2752 h2784)))
#print axioms discard_122_from_2560
end Erdos151.Order67.RankTwelveProfile
