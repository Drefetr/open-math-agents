import Order67ThirteenHighTwelveDiscard122Data

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 32000
set_option maxHeartbeats 0
private theorem h3840 : DiscardInterval discardProfile122 discardTable122 3840 3872 :=
  discard_interval_of_check _ _ 3840 32 (by decide +kernel)
private theorem h3872 : DiscardInterval discardProfile122 discardTable122 3872 3904 :=
  discard_interval_of_check _ _ 3872 32 (by decide +kernel)
private theorem h3904 : DiscardInterval discardProfile122 discardTable122 3904 3936 :=
  discard_interval_of_check _ _ 3904 32 (by decide +kernel)
private theorem h3936 : DiscardInterval discardProfile122 discardTable122 3936 3968 :=
  discard_interval_of_check _ _ 3936 32 (by decide +kernel)
private theorem h3968 : DiscardInterval discardProfile122 discardTable122 3968 4000 :=
  discard_interval_of_check _ _ 3968 32 (by decide +kernel)
private theorem h4000 : DiscardInterval discardProfile122 discardTable122 4000 4032 :=
  discard_interval_of_check _ _ 4000 32 (by decide +kernel)
private theorem h4032 : DiscardInterval discardProfile122 discardTable122 4032 4064 :=
  discard_interval_of_check _ _ 4032 32 (by decide +kernel)
private theorem h4064 : DiscardInterval discardProfile122 discardTable122 4064 4096 :=
  discard_interval_of_check _ _ 4064 32 (by decide +kernel)
theorem discard_122_from_3840 : DiscardInterval discardProfile122 discardTable122 3840 4096 :=
  (discard_interval_join (discard_interval_join (discard_interval_join h3840 h3872) (discard_interval_join h3904 h3936)) (discard_interval_join (discard_interval_join h3968 h4000) (discard_interval_join h4032 h4064)))
#print axioms discard_122_from_3840
end Erdos151.Order67.RankTwelveProfile
