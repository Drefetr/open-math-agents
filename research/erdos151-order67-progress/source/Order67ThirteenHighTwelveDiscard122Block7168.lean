import Order67ThirteenHighTwelveDiscard122Data

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 32000
set_option maxHeartbeats 0
private theorem h7168 : DiscardInterval discardProfile122 discardTable122 7168 7200 :=
  discard_interval_of_check _ _ 7168 32 (by decide +kernel)
private theorem h7200 : DiscardInterval discardProfile122 discardTable122 7200 7232 :=
  discard_interval_of_check _ _ 7200 32 (by decide +kernel)
private theorem h7232 : DiscardInterval discardProfile122 discardTable122 7232 7264 :=
  discard_interval_of_check _ _ 7232 32 (by decide +kernel)
private theorem h7264 : DiscardInterval discardProfile122 discardTable122 7264 7296 :=
  discard_interval_of_check _ _ 7264 32 (by decide +kernel)
private theorem h7296 : DiscardInterval discardProfile122 discardTable122 7296 7328 :=
  discard_interval_of_check _ _ 7296 32 (by decide +kernel)
private theorem h7328 : DiscardInterval discardProfile122 discardTable122 7328 7360 :=
  discard_interval_of_check _ _ 7328 32 (by decide +kernel)
private theorem h7360 : DiscardInterval discardProfile122 discardTable122 7360 7392 :=
  discard_interval_of_check _ _ 7360 32 (by decide +kernel)
private theorem h7392 : DiscardInterval discardProfile122 discardTable122 7392 7424 :=
  discard_interval_of_check _ _ 7392 32 (by decide +kernel)
theorem discard_122_from_7168 : DiscardInterval discardProfile122 discardTable122 7168 7424 :=
  (discard_interval_join (discard_interval_join (discard_interval_join h7168 h7200) (discard_interval_join h7232 h7264)) (discard_interval_join (discard_interval_join h7296 h7328) (discard_interval_join h7360 h7392)))
#print axioms discard_122_from_7168
end Erdos151.Order67.RankTwelveProfile
