import Order67ThirteenHighTwelveDiscard122Data

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 32000
set_option maxHeartbeats 0
private theorem h2816 : DiscardInterval discardProfile122 discardTable122 2816 2848 :=
  discard_interval_of_check _ _ 2816 32 (by decide +kernel)
private theorem h2848 : DiscardInterval discardProfile122 discardTable122 2848 2880 :=
  discard_interval_of_check _ _ 2848 32 (by decide +kernel)
private theorem h2880 : DiscardInterval discardProfile122 discardTable122 2880 2912 :=
  discard_interval_of_check _ _ 2880 32 (by decide +kernel)
private theorem h2912 : DiscardInterval discardProfile122 discardTable122 2912 2944 :=
  discard_interval_of_check _ _ 2912 32 (by decide +kernel)
private theorem h2944 : DiscardInterval discardProfile122 discardTable122 2944 2976 :=
  discard_interval_of_check _ _ 2944 32 (by decide +kernel)
private theorem h2976 : DiscardInterval discardProfile122 discardTable122 2976 3008 :=
  discard_interval_of_check _ _ 2976 32 (by decide +kernel)
private theorem h3008 : DiscardInterval discardProfile122 discardTable122 3008 3040 :=
  discard_interval_of_check _ _ 3008 32 (by decide +kernel)
private theorem h3040 : DiscardInterval discardProfile122 discardTable122 3040 3072 :=
  discard_interval_of_check _ _ 3040 32 (by decide +kernel)
theorem discard_122_from_2816 : DiscardInterval discardProfile122 discardTable122 2816 3072 :=
  (discard_interval_join (discard_interval_join (discard_interval_join h2816 h2848) (discard_interval_join h2880 h2912)) (discard_interval_join (discard_interval_join h2944 h2976) (discard_interval_join h3008 h3040)))
#print axioms discard_122_from_2816
end Erdos151.Order67.RankTwelveProfile
